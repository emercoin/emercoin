//ManageFvPage.cpp by Emercoin developers
#include <qt/ManageFvPage.h>
#include <qt/guiutil.h>
#include <qt/walletmodel.h>

#include <crypto/sha256.h>
#include <interfaces/wallet.h>
#include <key_io.h>

#include <QDialogButtonBox>
#include <QFile>
#include <QFileDialog>
#include <QFileInfo>
#include <QHBoxLayout>
#include <QHeaderView>
#include <QLabel>
#include <QLineEdit>
#include <QListWidget>
#include <QMessageBox>
#include <QPlainTextEdit>
#include <QProgressDialog>
#include <QPushButton>
#include <QStackedWidget>
#include <QTableWidget>
#include <QVBoxLayout>
#include <cassert>

enum { COLUMN_STATUS, COLUMN_VALIDATOR, COLUMN_ABOUT, COLUMN_CREATED, COLUMN_UPDATED, COLUMN_COUNT };

// Pale colors, for black text
static const QColor COLOR_RED(0xf4, 0xc7, 0xc3);
static const QColor COLOR_YELLOW(0xff, 0xf2, 0xb3);
static const QColor COLOR_GREEN(0xc8, 0xe6, 0xc9);

static QColor ageColor(const QDateTime& t)
{
    switch (FileValidator::age(t, QDateTime::currentDateTimeUtc())) {
    case FileValidator::AGE_MONTH: return COLOR_RED;
    case FileValidator::AGE_YEAR: return COLOR_YELLOW;
    case FileValidator::AGE_OLD: return COLOR_GREEN;
    case FileValidator::AGE_MIDDLE: break;
    }
    return {};
}

static QPushButton* newButton(const QString& text)
{
    auto button = new QPushButton(text);
    button->setAutoDefault(false); // Enter in the filter field must not press it
    return button;
}

static QLabel* newLabel(const QString& text = {})
{
    auto label = new QLabel(text);
    label->setWordWrap(true);
    return label;
}

//
// ValidatorPicker
//

ValidatorPicker::ValidatorPicker(WalletModel* model, QWidget* parent) : QWidget(parent)
{
    auto lay = new QVBoxLayout(this);
    lay->setContentsMargins(0, 0, 0, 0);
    _filter = new QLineEdit;
    _filter->setPlaceholderText(tr("Type a part of the name to filter the list"));
    _filter->setClearButtonEnabled(true);
    lay->addWidget(_filter);
    _list = new QListWidget;
    _list->addItems(FileValidator::myValidators(model));
    lay->addWidget(_list);
    connect(_filter, &QLineEdit::textChanged, this, &ValidatorPicker::applyFilter);
    applyFilter();
}

void ValidatorPicker::applyFilter()
{
    const QString filter = _filter->text().trimmed();
    QListWidgetItem* first = nullptr;
    for (int i = 0; i < _list->count(); ++i) {
        QListWidgetItem* item = _list->item(i);
        const bool match = item->text().contains(filter, Qt::CaseInsensitive);
        item->setHidden(!match);
        if (match && !first)
            first = item;
    }
    if (!_list->currentItem() || _list->currentItem()->isHidden())
        _list->setCurrentItem(first);
}

QString ValidatorPicker::current() const
{
    const QListWidgetItem* item = _list->currentItem();
    return item && !item->isHidden() ? item->text() : QString();
}

bool ValidatorPicker::isEmpty() const
{
    return _list->count() == 0;
}

//
// ManageFvPage
//

ManageFvPage::ManageFvPage(WalletModel* model, QWidget* parent) : QDialog(parent), _model(model)
{
    assert(model);
    setWindowTitle(tr("File Validator"));
    setWindowIcon(QIcon(":/icons/synced"));
    resize(900, 560);
    FileValidator::loadTrustedList(); // creates the file, so that the user can find and edit it

    auto lay = new QVBoxLayout(this);
    auto description = newLabel(tr(
        "<a href=\"https://emercoin.com/documentation/blockchain-services/fv/\">File Validator</a> "
        "shows who has signed a file. It doesn't tell if the file is safe: it is up to you, which validators to trust."));
    description->setOpenExternalLinks(true);
    lay->addWidget(description);

    auto layFile = new QHBoxLayout;
    lay->addLayout(layFile);
    _editFile = new QLineEdit;
    _editFile->setReadOnly(true);
    _editFile->setPlaceholderText(tr("Open a file to check it"));
    layFile->addWidget(_editFile);
    _btnOpen = newButton(tr("Open file..."));
    _btnOpen->setIcon(QIcon(":/qt-project.org/styles/commonstyle/images/standardbutton-open-32.png"));
    connect(_btnOpen, &QPushButton::clicked, this, &ManageFvPage::chooseFile);
    layFile->addWidget(_btnOpen);

    _pages = new QStackedWidget;
    lay->addWidget(_pages, 1);
    _pages->addWidget(new QWidget); // no file yet
    _pages->addWidget(_reportPage = createReportPage());
    _pages->addWidget(_editPage = createEditPage());
    _btnOpen->setFocus();
}

QWidget* ManageFvPage::createReportPage()
{
    auto page = new QWidget;
    auto lay = new QVBoxLayout(page);
    lay->setContentsMargins(0, 0, 0, 0);

    _recordLabel = newLabel();
    _recordLabel->setTextFormat(Qt::PlainText);
    _recordLabel->setTextInteractionFlags(Qt::TextSelectableByMouse);
    lay->addWidget(_recordLabel);

    lay->addWidget(newLabel(tr("Description (written by the record owner, not signed):")));
    _description = new QPlainTextEdit;
    _description->setReadOnly(true);
    lay->addWidget(_description, 1);

    lay->addWidget(newLabel(tr("Signatures:")));
    _table = new QTableWidget(0, COLUMN_COUNT);
    _table->setHorizontalHeaderLabels({tr("Status"), tr("Validator"), tr("About"), tr("Created (UTC)"), tr("Updated (UTC)")});
    for (int column : {COLUMN_CREATED, COLUMN_UPDATED})
        _table->horizontalHeaderItem(column)->setToolTip(tr("Color of the date:\nred - less than a month ago\nyellow - less than a year ago\ngreen - more than 5 years ago"));
    _table->setEditTriggers(QAbstractItemView::NoEditTriggers);
    _table->setSelectionBehavior(QAbstractItemView::SelectRows);
    _table->verticalHeader()->hide();
    _table->horizontalHeader()->setSectionResizeMode(QHeaderView::ResizeToContents);
    _table->horizontalHeader()->setSectionResizeMode(COLUMN_ABOUT, QHeaderView::Stretch);
    lay->addWidget(_table, 2);

    _summary = newLabel();
    lay->addWidget(_summary);

    auto buttons = new QHBoxLayout;
    lay->addLayout(buttons);
    auto btnCopy = newButton(tr("Copy to Clipboard"));
    btnCopy->setToolTip(tr("Copy the report to the clipboard and close this window"));
    connect(btnCopy, &QPushButton::clicked, this, &ManageFvPage::copyReport);
    buttons->addWidget(btnCopy);
    _btnSign = newButton(tr("Sign to Clipboard"));
    connect(_btnSign, &QPushButton::clicked, this, [this] {
        if (signToClipboard())
            reject();
    });
    buttons->addWidget(_btnSign);
    _btnEdit = newButton({});
    connect(_btnEdit, &QPushButton::clicked, this, &ManageFvPage::startEdit);
    buttons->addWidget(_btnEdit);
    buttons->addStretch();
    auto btnClose = newButton(tr("Close"));
    connect(btnClose, &QPushButton::clicked, this, &QDialog::reject);
    buttons->addWidget(btnClose);
    return page;
}

QWidget* ManageFvPage::createEditPage()
{
    auto page = new QWidget;
    auto lay = new QVBoxLayout(page);
    lay->setContentsMargins(0, 0, 0, 0);

    _editLabel = newLabel();
    _editLabel->setTextFormat(Qt::PlainText);
    _editLabel->setTextInteractionFlags(Qt::TextSelectableByMouse);
    lay->addWidget(_editLabel);

    lay->addWidget(newLabel(tr("Description of the file and its signatures:")));
    _value = new QPlainTextEdit;
    _value->setPlaceholderText(tr("Free text, for example:\nEmercoin core wallet, full node\nFile: emercoin-setup.exe\nDownload: https://emercoin.com"));
    lay->addWidget(_value, 2);

    lay->addWidget(newLabel(tr("Sign as one of the validators (val:...) in this wallet:")));
    auto layPicker = new QHBoxLayout;
    lay->addLayout(layPicker, 1);
    _picker = new ValidatorPicker(_model);
    layPicker->addWidget(_picker);
    _btnAddSignature = newButton(tr("Add signature"));
    layPicker->addWidget(_btnAddSignature, 0, Qt::AlignTop);
    connect(_btnAddSignature, &QPushButton::clicked, this, &ManageFvPage::addSignature);
    connect(_picker->filterEdit(), &QLineEdit::returnPressed, this, &ManageFvPage::addSignature);
    connect(_picker->list(), &QListWidget::itemDoubleClicked, this, &ManageFvPage::addSignature);
    if (_picker->isEmpty()) {
        _picker->setEnabled(false);
        _btnAddSignature->setEnabled(false);
        _picker->filterEdit()->setPlaceholderText(tr("This wallet has no active val:... names"));
    }

    auto buttons = new QHBoxLayout;
    lay->addLayout(buttons);
    buttons->addStretch();
    _btnCopyRecord = newButton(tr("Copy to NVS edit"));
    _btnCopyRecord->setToolTip(tr("Copy name and value to 'Manage names' page and close this window"));
    connect(_btnCopyRecord, &QPushButton::clicked, this, &QDialog::accept);
    buttons->addWidget(_btnCopyRecord);
    auto btnCancel = newButton(tr("Cancel"));
    connect(btnCancel, &QPushButton::clicked, this, &QDialog::reject);
    buttons->addWidget(btnCancel);
    _btnCopyRecord->setEnabled(false);
    connect(_value, &QPlainTextEdit::textChanged, this, [this] {
        _btnCopyRecord->setEnabled(!value().isEmpty());
    });
    return page;
}

QString ManageFvPage::value() const
{
    return _value->toPlainText().trimmed();
}

void ManageFvPage::chooseFile()
{
    const QString path = QFileDialog::getOpenFileName(this, tr("Choose a file to check"));
    if (!path.isEmpty())
        openFile(path);
}

bool ManageFvPage::hashFile(const QString& path, QByteArray& hash)
{
    QFile file(path);
    if (!QFileInfo(path).isFile() || !file.open(QFile::ReadOnly)) {
        QMessageBox::critical(this, windowTitle(), tr("Can't open the file %1: %2").arg(path, file.errorString()));
        return false;
    }

    // The modal progress dialog keeps the window alive while a big file is read
    QProgressDialog progress(tr("Reading the file..."), tr("Cancel"), 0, 1000, this);
    progress.setWindowModality(Qt::WindowModal);
    CSHA256 sha256;
    QByteArray buf(1 << 20, Qt::Uninitialized);
    const qint64 size = file.size();
    qint64 done = 0;
    while (true) {
        const qint64 n = file.read(buf.data(), buf.size());
        if (n < 0) {
            QMessageBox::critical(this, windowTitle(), tr("Can't read the file %1: %2").arg(path, file.errorString()));
            return false;
        }
        if (n == 0)
            break;
        sha256.Write(reinterpret_cast<const unsigned char*>(buf.constData()), n);
        done += n;
        progress.setValue(size > 0 ? qMin<qint64>(999, done * 1000 / size) : 0);
        if (progress.wasCanceled())
            return false;
    }
    hash.resize(CSHA256::OUTPUT_SIZE);
    sha256.Finalize(reinterpret_cast<unsigned char*>(hash.data()));
    return true;
}

void ManageFvPage::openFile(const QString& path)
{
    QByteArray hash;
    if (!hashFile(path, hash))
        return;
    _editFile->setText(path);
    _pages->setCurrentIndex(0);
    _report = FileValidator::check(QFileInfo(path).fileName(), FileValidator::nvsName(hash));

    if (!_report.error.isEmpty()) {
        QMessageBox::warning(this, windowTitle(), _report.error);
        return;
    }
    if (_report.record.exists) {
        showReport();
        return;
    }
    if (_report.pending) {
        QMessageBox::information(this, windowTitle(),
            tr("The record for this file waits for confirmation in the blockchain. Please check the file again later."));
        return;
    }

    QMessageBox box(QMessageBox::Question, windowTitle(),
        tr("The hash of this file is not found in the blockchain. Create a new record?") + "\n\n" + _report.name,
        QMessageBox::NoButton, this);
    auto btnCreate = box.addButton(tr("Create new record"), QMessageBox::AcceptRole);
    auto btnSign = box.addButton(tr("Sign to Clipboard"), QMessageBox::ActionRole);
    btnSign->setEnabled(!_picker->isEmpty());
    btnSign->setToolTip(_picker->isEmpty() ? tr("This wallet has no active val:... names")
        : tr("Sign the file and copy the signature to the clipboard, to send it to the one who will create the record"));
    auto btnClose = box.addButton(tr("Close"), QMessageBox::RejectRole);
    box.setDefaultButton(btnCreate);
    box.setEscapeButton(btnClose);
    box.exec();
    if (box.clickedButton() == btnCreate) {
        startEdit();
        return;
    }
    if (box.clickedButton() == btnSign)
        signToClipboard();
    reject();
}

void ManageFvPage::showReport()
{
    const FileValidator::NameInfo& record = _report.record;
    QStringList lines{_report.name};
    if (!record.active)
        lines << (record.deleted ? tr("DELETED: this record is no longer valid") : tr("EXPIRED: this record is no longer valid"));
    lines << tr("Created: %1   Updated: %2").arg(FileValidator::dateToString(record.created), FileValidator::dateToString(record.updated));
    if (_report.pending)
        lines << tr("A change of this record waits for confirmation.");
    _recordLabel->setText(lines.join('\n'));
    QStringList description;
    for (const QString& line : _report.description.split('\n'))
        description << FileValidator::printable(line);
    _description->setPlainText(description.join('\n'));

    bool trustedRevoked = false;
    _table->setRowCount(0);
    for (const FileValidator::Signature& s : _report.signatures) {
        const int row = _table->rowCount();
        _table->insertRow(row);
        QString validator = s.validator;
        if (!validator.isEmpty() && s.score != "100")
            validator += tr(" (score %1)").arg(s.score);
        QString about = FileValidator::printable(s.info.value.section('\n', 0, 0)).left(200);
        if (!s.reason.isEmpty())
            about = about.isEmpty() ? s.reason : s.reason + " - " + about;
        const QStringList cells{FileValidator::statusToString(s.status), validator, about,
            FileValidator::dateToString(s.info.created).remove(" UTC"), FileValidator::dateToString(s.info.updated).remove(" UTC")};
        const bool revoked = s.trusted && s.status == FileValidator::REVOKED;
        trustedRevoked |= revoked;
        // Trusted validators are shown only by the font and color: a text could be imitated in a name or its value
        const QColor rowColor = !s.trusted || s.status == FileValidator::FAILED ? QColor() : revoked ? COLOR_RED : COLOR_GREEN;
        for (int column = 0; column < COLUMN_COUNT; ++column) {
            auto item = new QTableWidgetItem(cells[column]);
            item->setToolTip(cells[column].toHtmlEscaped());
            QColor color = rowColor;
            if (column == COLUMN_CREATED || column == COLUMN_UPDATED) // a bad signature says nothing about the validator
                color = s.status == FileValidator::FAILED ? QColor() : ageColor(column == COLUMN_CREATED ? s.info.created : s.info.updated);
            if (rowColor.isValid()) {
                QFont font = item->font();
                font.setBold(true);
                item->setFont(font);
            }
            if (color.isValid()) {
                item->setBackground(color);
                item->setForeground(Qt::black);
            } else if (!rowColor.isValid() && s.status != FileValidator::PASSED) {
                item->setForeground(Qt::gray);
            }
            _table->setItem(row, column, item);
        }
    }

    const FileValidator::TrustedList& list = _report.trustedList;
    QStringList summary{"<b>" + _report.summary().toHtmlEscaped() + "</b>"};
    if (trustedRevoked)
        summary << tr("A validator you trust has revoked its signature.");
    else if (_report.trustedCount() == 0)
        summary << tr("No valid signatures of the validators on your list.");
    if (!list.error.isEmpty())
        summary << tr("Can't read your list of trusted validators: %1").arg(list.error).toHtmlEscaped();
    if (!list.badLines.isEmpty())
        summary << tr("Your list of trusted validators has wrong lines: %1").arg(list.badLines.join(", ")).toHtmlEscaped();
    _summary->setText(summary.join("<br/>"));
    _summary->setToolTip(tr("The validators you trust are listed in the file %1").arg(list.path).toHtmlEscaped());

    const bool canSign = record.active && !_picker->isEmpty();
    _btnSign->setEnabled(canSign);
    _btnSign->setToolTip(canSign ? tr("Sign the file and copy the signature to the clipboard, to send it to the owner of this record")
        : record.active ? tr("This wallet has no active val:... names") : tr("This record is no longer valid"));

    const bool canEdit = !record.active || _model->wallet().isSpendable(DecodeDestination(record.address.toStdString()));
    _btnEdit->setText(record.active ? tr("Edit") : tr("Create new"));
    _btnEdit->setEnabled(canEdit && !_report.pending);
    _btnEdit->setToolTip(_report.pending ? tr("A change of this record waits for confirmation")
        : canEdit ? QString() : tr("This record belongs to another wallet"));
    _pages->setCurrentWidget(_reportPage);
}

void ManageFvPage::startEdit()
{
    _btnOpen->setEnabled(false); // another file would discard the text
    _editLabel->setText(_report.name);
    _value->setPlainText(_report.record.value);
    _pages->setCurrentWidget(_editPage);
    _value->setFocus();
}

QString ManageFvPage::sign(const QString& validator)
{
    QString error;
    const QString line = FileValidator::sign(_model, validator, _report.name, error);
    if (line.isEmpty())
        QMessageBox::critical(this, windowTitle(), error);
    return line;
}

void ManageFvPage::addSignature()
{
    const QString validator = _picker->current();
    if (validator.isEmpty())
        return;
    const QString line = sign(validator);
    if (line.isEmpty())
        return;
    QString text = _value->toPlainText();
    if (!text.isEmpty() && !text.endsWith('\n'))
        text += '\n';
    _value->setPlainText(text + line);
    _value->moveCursor(QTextCursor::End);
}

void ManageFvPage::copyReport()
{
    GUIUtil::setClipboard(_report.toText());
    reject();
}

bool ManageFvPage::signToClipboard()
{
    QDialog dlg(this);
    dlg.setWindowTitle(tr("Sign the file"));
    auto lay = new QVBoxLayout(&dlg);
    lay->addWidget(newLabel(tr("Sign as one of the validators (val:...) in this wallet.\nThe signature will be copied to the clipboard.")));
    auto picker = new ValidatorPicker(_model);
    lay->addWidget(picker);
    auto box = new QDialogButtonBox(QDialogButtonBox::Ok | QDialogButtonBox::Cancel);
    lay->addWidget(box);
    connect(box, &QDialogButtonBox::accepted, &dlg, &QDialog::accept);
    connect(box, &QDialogButtonBox::rejected, &dlg, &QDialog::reject);
    connect(picker->list(), &QListWidget::itemDoubleClicked, &dlg, &QDialog::accept);
    if (dlg.exec() != QDialog::Accepted || picker->current().isEmpty())
        return false;
    const QString line = sign(picker->current());
    if (line.isEmpty())
        return false;
    GUIUtil::setClipboard(line);
    return true;
}
