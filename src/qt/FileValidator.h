//FileValidator.h by Emercoin developers
#pragma once
#include <QCoreApplication>
#include <QDateTime>
#include <QList>
#include <QSet>
#include <QString>
#include <QStringList>

class WalletModel;

/**
 * File Validator (FV): who has signed this file?
 *
 * The name "fv:sha256=<hash of the file>" holds a free text and the signature
 * lines "SIG=validator|score|signature". A validator owns the name
 * "val:validator", and signs the string "validator|score|fv:sha256=<hash>" with
 * the address of that name. To revoke all its signatures, a validator moves its
 * name to another address.
 *
 * A valid signature only shows who has signed the file. Which validators to
 * trust is up to the user, see TrustedList.
 *
 * Reference implementation: https://github.com/emercoin/FV
 */
class FileValidator
{
    Q_DECLARE_TR_FUNCTIONS(FileValidator)
public:
    /** The current state of a name */
    struct NameInfo {
        bool exists = false;
        bool active = false;  //!< neither expired nor deleted
        bool deleted = false;
        QString address;
        QString value;        //!< for a deleted name: the last value it had
        QDateTime created;    //!< start of the current life of the name
        QDateTime updated;    //!< last operation
    };

    /** A signature line, split into its fields */
    struct SigLine {
        QString validator, score, signature;
    };

    enum Status {
        PASSED,  //!< signed by the current address of the validator
        REVOKED, //!< signed by a former address of the validator
        FAILED,
    };
    /** How long ago a validator's name was created or updated: a fresh one deserves less confidence */
    enum Age {
        AGE_MONTH,  //!< less than a month
        AGE_YEAR,   //!< less than a year
        AGE_MIDDLE, //!< 1 to 5 years, or not known
        AGE_OLD,    //!< more than 5 years
    };
    struct Signature {
        Status status = FAILED;
        QString reason;       //!< why the signature is not valid
        QString validator;    //!< empty for a malformed line
        QString score;
        bool trusted = false; //!< the validator is on the user's list
        NameInfo info;        //!< state of the validator's name
    };

    /** The validators trusted by the user, from the file fv-trusted.txt in the data directory */
    struct TrustedList {
        QSet<QString> names;
        QStringList badLines;
        QString path;
        QString error;
    };

    struct Report {
        QString error;        //!< the check was not possible
        QString fileName;
        QString name;         //!< the NVS name, fv:sha256=...
        bool pending = false; //!< an operation with this name waits for confirmation
        NameInfo record;
        QString description;  //!< the value without the signature lines
        QList<Signature> signatures;
        TrustedList trustedList;

        int trustedCount() const { return countPassed(true); }
        int otherCount() const { return countPassed(false); }
        int invalidCount() const;
        QString summary() const;
        QString toText() const;
    private:
        int countPassed(bool trusted) const;
    };

    static QString nvsName(const QByteArray& sha256) { return "fv:sha256=" + sha256.toHex(); }
    static bool isValidatorName(const QString& s);
    static bool parseSigLine(const QString& line, SigLine& ret);
    static TrustedList parseTrustedList(const QByteArray& contents);
    static TrustedList loadTrustedList();
    /** Drop control and invisible characters: names and values come from strangers */
    static QString printable(const QString& s);
    static QString dateToString(const QDateTime& t);
    static QString statusToString(Status s);
    static Age age(const QDateTime& t, const QDateTime& now);

    /** Look the name up and check all signatures of its record */
    static Report check(const QString& fileName, const QString& name);

    /** Active val:* names of the wallet, without the prefix */
    static QStringList myValidators(WalletModel* model);
    /** Make a "SIG=..." line; asks to unlock the wallet if needed. Returns an empty string on failure */
    static QString sign(WalletModel* model, const QString& validator, const QString& name, QString& error);
};
