//FileValidator.cpp by Emercoin developers
#include <qt/FileValidator.h>
#include <qt/QNameCoin.h>
#include <qt/guiutil.h>
#include <qt/walletmodel.h>

#include <hash.h>
#include <interfaces/wallet.h>
#include <key.h>
#include <key_io.h>
#include <namecoin.h>
#include <pubkey.h>
#include <txmempool.h>
#include <util/strencodings.h>
#include <util/system.h>
#include <util/validation.h> // For strMessageMagic
#include <validation.h>
#include <wallet/wallet.h> // For DecodeNameOutput

#include <QFile>
#include <QMap>
#include <set>

static const QString VALIDATOR_PREFIX = "val:";
static const QString SIG_PREFIX = "SIG=";
static const QString DEFAULT_SCORE = "100"; // the score is reserved for future use
static const char* const TRUSTED_LIST_FILENAME = "fv-trusted.txt";
static const char* const TRUSTED_LIST_TEMPLATE =
    "# Validators you trust, for the File Validator window.\n"
    "# One name per line, without the prefix \"val:\". Example:\n"
    "#emercoin\n";

bool NameActive(const CNameVal& name, int currentBlockHeight);

static bool hasOnly(const QString& s, const char* allowed)
{
    const QString set = QString::fromLatin1(allowed);
    for (QChar c : s)
        if (!set.contains(c))
            return false;
    return !s.isEmpty();
}

bool FileValidator::isValidatorName(const QString& s)
{
    // No digits and no capital letters: they make look-alike names
    return hasOnly(s, "abcdefghijklmnopqrstuvwxyz-.");
}

bool FileValidator::parseSigLine(const QString& line, SigLine& ret)
{
    if (!line.startsWith(SIG_PREFIX))
        return false;
    const QStringList parts = line.mid(SIG_PREFIX.size()).split('|');
    if (parts.size() < 3)
        return false;
    ret.validator = parts[0];
    ret.score = parts[1];
    ret.signature = parts[2].trimmed();
    return isValidatorName(ret.validator) && hasOnly(ret.score, "0123456789-.") && !ret.signature.isEmpty();
}

FileValidator::TrustedList FileValidator::parseTrustedList(const QByteArray& contents)
{
    TrustedList ret;
    QString text = QString::fromUtf8(contents);
    if (text.startsWith(QChar(QChar::ByteOrderMark)))
        text.remove(0, 1);
    for (QString line : text.split('\n')) {
        line = line.trimmed();
        if (line.isEmpty() || line.startsWith('#'))
            continue;
        const QString name = line.startsWith(VALIDATOR_PREFIX) ? line.mid(VALIDATOR_PREFIX.size()) : line;
        if (isValidatorName(name))
            ret.names << name;
        else
            ret.badLines << line;
    }
    return ret;
}

FileValidator::TrustedList FileValidator::loadTrustedList()
{
    const QString path = GUIUtil::boostPathToQString(GetDataDir(false) / TRUSTED_LIST_FILENAME);
    QFile file(path);
    if (!file.exists() && file.open(QFile::WriteOnly | QFile::Text)) {
        file.write(TRUSTED_LIST_TEMPLATE);
        file.close();
    }
    TrustedList ret;
    if (file.open(QFile::ReadOnly))
        ret = parseTrustedList(file.readAll());
    else
        ret.error = file.errorString();
    ret.path = path;
    return ret;
}

QString FileValidator::printable(const QString& s)
{
    QVector<uint> ret;
    for (uint c : s.toUcs4())
        if (QChar::isPrint(c))
            ret << c;
    return QString::fromUcs4(ret.constData(), ret.size());
}

QString FileValidator::dateToString(const QDateTime& t)
{
    return t.isValid() ? t.toUTC().toString("yyyy-MM-dd HH:mm") + " UTC" : QString();
}

QString FileValidator::statusToString(Status s)
{
    return s == PASSED ? "PASSED" : s == REVOKED ? "REVOKED" : "FAIL";
}

FileValidator::Age FileValidator::age(const QDateTime& t, const QDateTime& now)
{
    if (!t.isValid())
        return AGE_MIDDLE;
    return t > now.addMonths(-1) ? AGE_MONTH
        : t > now.addYears(-1) ? AGE_YEAR
        : t < now.addYears(-5) ? AGE_OLD : AGE_MIDDLE;
}

static CNameVal toNameVal(const QString& s)
{
    return nameValFromString(s.toStdString());
}

// The key of an address that can sign messages: p2pkh or p2wpkh
static bool addressToKeyID(const QString& address, CKeyID& ret)
{
    const CTxDestination dest = DecodeDestination(address.toStdString());
    if (const PKHash* pkhash = boost::get<PKHash>(&dest))
        ret = CKeyID(*pkhash);
    else if (const WitnessV0KeyHash* wpkh = boost::get<WitnessV0KeyHash>(&dest))
        ret = CKeyID(*wpkh);
    else
        return false;
    return true;
}

static uint256 messageHash(const QString& message)
{
    CHashWriter ss(SER_GETHASH, 0);
    ss << strMessageMagic;
    ss << message.toStdString();
    return ss.GetHash();
}

static QString messageToSign(const QString& validator, const QString& score, const QString& name)
{
    return validator + '|' + score + '|' + name;
}

static bool readNameOp(const CNameOperation& op, NameTxInfo& nti, QDateTime& time)
{
    nti = NameTxInfo(); // DecodeNameOutput() appends to the value
    CTransactionRef tx;
    if (!g_txindex || !g_txindex->FindTx(op.txPos, tx) || !DecodeNameOutput(tx, op.nOut, nti, true, nullptr))
        return false;
    time = QDateTime::fromSecsSinceEpoch(tx->nTime, Qt::UTC);
    return true;
}

static bool readNameInfo(const QString& name, FileValidator::NameInfo& ret)
{
    LOCK(cs_main);
    const CNameVal nameVal = toNameVal(name);
    CNameRecord rec;
    if (!pNameDB->ReadName(nameVal, rec) || rec.vNameOp.empty())
        return true; // no such name

    NameTxInfo nti;
    QDateTime time;
    if (!readNameOp(rec.vNameOp[rec.nLastActiveChainIndex], nti, ret.created))
        return false;
    if (!readNameOp(rec.vNameOp.back(), nti, ret.updated))
        return false;
    ret.address = QString::fromStdString(nti.strAddress);
    ret.deleted = rec.deleted();
    if (ret.deleted && rec.vNameOp.size() > 1 && !readNameOp(rec.vNameOp[rec.vNameOp.size() - 2], nti, time))
        return false;
    ret.value = QString::fromUtf8(reinterpret_cast<const char*>(nti.value.data()), nti.value.size());
    ret.active = NameActive(nameVal, -1);
    ret.exists = true;
    return true;
}

// All keys the name has ever belonged to
static std::set<CKeyID> readNameKeys(const QString& name)
{
    std::set<CKeyID> ret;
    LOCK(cs_main);
    CNameRecord rec;
    if (!pNameDB->ReadName(toNameVal(name), rec))
        return ret;
    for (const CNameOperation& op : rec.vNameOp) {
        NameTxInfo nti;
        QDateTime time;
        CKeyID key;
        if (op.op != OP_NAME_DELETE && readNameOp(op, nti, time) && addressToKeyID(QString::fromStdString(nti.strAddress), key))
            ret.insert(key);
    }
    return ret;
}

FileValidator::Report FileValidator::check(const QString& fileName, const QString& name)
{
    Report ret;
    ret.fileName = fileName;
    ret.name = name;
    ret.trustedList = loadTrustedList();

    if (::ChainstateActive().IsInitialBlockDownload()) {
        ret.error = tr("The node is still catching up with the network, so the file can't be checked yet.");
        return ret;
    }
    if (!g_txindex) {
        ret.error = tr("The transaction index is disabled, so the file can't be checked.");
        return ret;
    }
    const QString readError = tr("Can't read the name %1 from the blockchain.");
    if (!readNameInfo(name, ret.record)) {
        ret.error = readError.arg(name);
        return ret;
    }
    {
        LOCK(mempool.cs);
        const auto it = mapNamePending.find(toNameVal(name));
        ret.pending = it != mapNamePending.end() && !it->second.empty();
    }

    // One validator can have many lines, so keep what is read from disk
    QMap<QString, NameInfo> infos;
    QMap<QString, std::set<CKeyID>> formerKeys;
    QStringList description;
    for (QString line : ret.record.value.split('\n')) {
        if (line.endsWith('\r'))
            line.chop(1);
        if (!line.startsWith(SIG_PREFIX)) {
            description << line;
            continue;
        }
        Signature sig;
        SigLine parsed;
        if (!parseSigLine(line, parsed)) {
            sig.reason = tr("malformed signature line");
            ret.signatures << sig;
            continue;
        }
        sig.validator = parsed.validator;
        sig.score = parsed.score;
        sig.trusted = ret.trustedList.names.contains(sig.validator);

        const QString valName = VALIDATOR_PREFIX + sig.validator;
        if (!infos.contains(valName)) {
            NameInfo info;
            if (!readNameInfo(valName, info)) {
                ret.error = readError.arg(valName);
                return ret;
            }
            infos[valName] = info;
        }
        sig.info = infos[valName];

        bool fInvalid = false;
        const std::vector<unsigned char> vchSig = DecodeBase64(parsed.signature.toStdString().c_str(), &fInvalid);
        CPubKey pubkey;
        CKeyID key;
        if (!sig.info.exists) {
            sig.reason = tr("validator not found");
        } else if (!sig.info.active) {
            sig.reason = sig.info.deleted ? tr("validator name is deleted") : tr("validator name has expired");
        } else if (fInvalid || !pubkey.RecoverCompact(messageHash(messageToSign(sig.validator, sig.score, name)), vchSig)) {
            sig.reason = tr("malformed signature");
        } else if (!addressToKeyID(sig.info.address, key)) {
            sig.reason = tr("address of the validator can't sign");
        } else if (pubkey.GetID() == key) {
            sig.status = PASSED;
        } else {
            if (!formerKeys.contains(valName))
                formerKeys[valName] = readNameKeys(valName);
            if (formerKeys[valName].count(pubkey.GetID())) {
                sig.status = REVOKED;
                sig.reason = tr("signed by a former address of the validator");
            } else {
                sig.reason = tr("not signed by this validator");
            }
        }
        ret.signatures << sig;
    }
    ret.description = description.join('\n').trimmed();
    return ret;
}

int FileValidator::Report::countPassed(bool trusted) const
{
    // Count validators, not lines: a line can be repeated
    QSet<QString> validators;
    for (const Signature& s : signatures)
        if (s.status == PASSED && s.trusted == trusted)
            validators << s.validator;
    return validators.size();
}

int FileValidator::Report::invalidCount() const
{
    int ret = 0;
    for (const Signature& s : signatures)
        ret += s.status != PASSED;
    return ret;
}

QString FileValidator::Report::summary() const
{
    return tr("Trusted: %1   Other: %2   Invalid: %3").arg(trustedCount()).arg(otherCount()).arg(invalidCount());
}

QString FileValidator::Report::toText() const
{
    QString ret;
    ret += tr("File:    %1").arg(printable(fileName)) + '\n';
    ret += tr("Record:  %1").arg(name) + '\n';
    if (!record.active)
        ret += (record.deleted ? tr("DELETED: this record is no longer valid") : tr("EXPIRED: this record is no longer valid")) + '\n';
    ret += tr("Created: %1").arg(dateToString(record.created)) + '\n';
    ret += tr("Updated: %1").arg(dateToString(record.updated)) + "\n\n";

    // Mark each line, so that the description can't pass for a part of the report
    ret += tr("Description (written by the record owner, not signed):") + '\n';
    for (const QString& line : description.split('\n'))
        ret += "  > " + printable(line) + '\n';

    ret += '\n' + tr("Signatures:") + '\n';
    for (const Signature& s : signatures) {
        ret += "  " + statusToString(s.status).leftJustified(8);
        if (!s.validator.isEmpty()) {
            ret += s.validator;
            if (s.score != DEFAULT_SCORE)
                ret += '|' + s.score;
        }
        if (s.trusted)
            ret += ' ' + tr("[trusted]");
        if (!s.reason.isEmpty())
            ret += (s.validator.isEmpty() ? "" : ": ") + s.reason;
        ret += '\n';
        if (s.info.exists) {
            ret += "          > " + printable(s.info.value.section('\n', 0, 0)).left(100) + '\n';
            ret += "          " + tr("created %1, updated %2").arg(dateToString(s.info.created), dateToString(s.info.updated)) + '\n';
        }
    }
    if (signatures.isEmpty())
        ret += "  " + tr("none") + '\n';
    ret += '\n' + summary() + '\n';
    return ret;
}

QStringList FileValidator::myValidators(WalletModel* model)
{
    QStringList ret;
    for (const QString& name : QNameCoin::myNamesStartingWith(VALIDATOR_PREFIX, model)) {
        const QString validator = name.mid(VALIDATOR_PREFIX.size());
        if (isValidatorName(validator) && QNameCoin::nameActive(name))
            ret << validator;
    }
    return ret;
}

QString FileValidator::sign(WalletModel* model, const QString& validator, const QString& name, QString& error)
{
    NameInfo info;
    CKeyID keyID;
    if (!readNameInfo(VALIDATOR_PREFIX + validator, info) || !info.active) {
        error = tr("The name %1 is not active.").arg(VALIDATOR_PREFIX + validator);
        return {};
    }
    if (!addressToKeyID(info.address, keyID)) {
        error = tr("The address %1 can't sign messages.").arg(info.address);
        return {};
    }

    WalletModel::UnlockContext ctx(model->requestUnlock());
    if (!ctx.isValid()) {
        error = tr("Wallet unlock was cancelled.");
        return {};
    }
    CKey key;
    if (!model->wallet().getPrivKey(keyID, key)) {
        error = tr("The wallet has no private key for the address %1.").arg(info.address);
        return {};
    }
    std::vector<unsigned char> vchSig;
    if (!key.SignCompact(messageHash(messageToSign(validator, DEFAULT_SCORE, name)), vchSig)) {
        error = tr("Message signing failed.");
        return {};
    }
    return SIG_PREFIX + validator + '|' + DEFAULT_SCORE + '|' + QString::fromStdString(EncodeBase64(vchSig.data(), vchSig.size()));
}
