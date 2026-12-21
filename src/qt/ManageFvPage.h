//ManageFvPage.h by Emercoin developers
#pragma once
#include <qt/FileValidator.h>

#include <QDialog>

class QLabel;
class QLineEdit;
class QListWidget;
class QPlainTextEdit;
class QPushButton;
class QStackedWidget;
class QTableWidget;
class WalletModel;

/** List of the wallet's own validators, filtered by a substring */
class ValidatorPicker : public QWidget
{
public:
    ValidatorPicker(WalletModel* model, QWidget* parent = nullptr);
    QString current() const;
    bool isEmpty() const;
    QLineEdit* filterEdit() const { return _filter; }
    QListWidget* list() const { return _list; }
private:
    QLineEdit* _filter = nullptr;
    QListWidget* _list = nullptr;
    void applyFilter();
};

/** File Validator: shows who has signed a file, and prepares a name record with signatures */
class ManageFvPage : public QDialog
{
public:
    ManageFvPage(WalletModel* model, QWidget* parent = nullptr);

    // The record to copy to the 'Manage names' page, when the dialog is accepted
    QString name() const { return _report.name; }
    QString value() const;
    bool isUpdate() const { return _report.record.active; }

    void openFile(const QString& path);
private:
    WalletModel* const _model;
    FileValidator::Report _report;

    QLineEdit* _editFile = nullptr;
    QPushButton* _btnOpen = nullptr;
    QStackedWidget* _pages = nullptr;

    QWidget* _reportPage = nullptr;
    QLabel* _recordLabel = nullptr;
    QPlainTextEdit* _description = nullptr;
    QTableWidget* _table = nullptr;
    QLabel* _summary = nullptr;
    QPushButton* _btnSign = nullptr;
    QPushButton* _btnEdit = nullptr;

    QWidget* _editPage = nullptr;
    QLabel* _editLabel = nullptr;
    QPlainTextEdit* _value = nullptr;
    ValidatorPicker* _picker = nullptr;
    QPushButton* _btnAddSignature = nullptr;
    QPushButton* _btnCopyRecord = nullptr;

    QWidget* createReportPage();
    QWidget* createEditPage();
    void chooseFile();
    bool hashFile(const QString& path, QByteArray& hash);
    void showReport();
    void startEdit();
    void addSignature();
    void copyReport();
    bool signToClipboard(); // false if cancelled or failed
    QString sign(const QString& validator);
};
