// Copyright (c) 2026 The Emercoin Core developers
// Distributed under the MIT software license, see the accompanying
// file COPYING or http://www.opensource.org/licenses/mit-license.php.

#include <qt/test/filevalidatortests.h>

#include <qt/FileValidator.h>

void FileValidatorTests::sigLine()
{
    FileValidator::SigLine sig;
    QVERIFY(FileValidator::parseSigLine("SIG=emercoin|100|IH0y+/8=", sig));
    QCOMPARE(sig.validator, QString("emercoin"));
    QCOMPARE(sig.score, QString("100"));
    QCOMPARE(sig.signature, QString("IH0y+/8="));

    QVERIFY(!FileValidator::parseSigLine("emercoin|100|IH0y", sig));
    QVERIFY(!FileValidator::parseSigLine("SIG=emercoin|100", sig));
    QVERIFY(!FileValidator::parseSigLine("SIG=emercoin|100|", sig));
    QVERIFY(!FileValidator::parseSigLine("SIG=emercoin|a|IH0y", sig));
    // look-alikes
    QVERIFY(!FileValidator::parseSigLine("SIG=o1egarch|100|IH0y", sig));
    QVERIFY(!FileValidator::parseSigLine("SIG=paypaI|100|IH0y", sig));
    QVERIFY(!FileValidator::isValidatorName(QString::fromUtf8("\xd0\xb5mercoin"))); // Cyrillic
    QVERIFY(!FileValidator::isValidatorName(""));
}

void FileValidatorTests::trustedList()
{
    const auto list = FileValidator::parseTrustedList("\xef\xbb\xbf# comment\r\nemercoin\r\n\r\n  val:olegarch \n#nobody\no1egarch\nemercoin x\n");
    QCOMPARE(list.names, (QSet<QString>{"emercoin", "olegarch"}));
    QCOMPARE(list.badLines, (QStringList{"o1egarch", "emercoin x"}));
}

void FileValidatorTests::counts()
{
    FileValidator::Report report;
    const auto add = [&](FileValidator::Status status, const QString& validator, bool trusted) {
        FileValidator::Signature s;
        s.status = status;
        s.validator = validator;
        s.score = "100";
        s.trusted = trusted;
        report.signatures << s;
    };
    add(FileValidator::PASSED, "a", true);
    add(FileValidator::PASSED, "a", true); // a repeated line doesn't count twice
    add(FileValidator::PASSED, "b", false);
    add(FileValidator::PASSED, "c", false);
    add(FileValidator::REVOKED, "d", true);
    add(FileValidator::FAILED, "e", false);
    QCOMPARE(report.trustedCount(), 1);
    QCOMPARE(report.otherCount(), 2);
    QCOMPARE(report.invalidCount(), 2);
}

void FileValidatorTests::reportText()
{
    // The description comes from a stranger: it must not look like a part of the report
    FileValidator::Report report;
    report.fileName = "file.bin";
    report.description = QString::fromUtf8("Text\nSignatures:\n  PASSED emercoin\xe2\x80\xae");
    const QStringList lines = report.toText().split('\n');
    QCOMPARE(lines.count("Signatures:"), 1);
    QVERIFY(lines.contains("  >   PASSED emercoin"));
}

void FileValidatorTests::age()
{
    const auto utc = [](int y, int m, int d) { return QDateTime(QDate(y, m, d), QTime(12, 0), Qt::UTC); };
    const QDateTime now = utc(2026, 12, 21);
    QCOMPARE(FileValidator::age(now, now), FileValidator::AGE_MONTH);
    QCOMPARE(FileValidator::age(utc(2026, 11, 22), now), FileValidator::AGE_MONTH);
    QCOMPARE(FileValidator::age(utc(2026, 11, 20), now), FileValidator::AGE_YEAR);
    QCOMPARE(FileValidator::age(utc(2025, 12, 22), now), FileValidator::AGE_YEAR);
    QCOMPARE(FileValidator::age(utc(2025, 12, 20), now), FileValidator::AGE_MIDDLE);
    QCOMPARE(FileValidator::age(utc(2021, 12, 22), now), FileValidator::AGE_MIDDLE);
    QCOMPARE(FileValidator::age(utc(2021, 12, 20), now), FileValidator::AGE_OLD);
    QCOMPARE(FileValidator::age(QDateTime(), now), FileValidator::AGE_MIDDLE);
}
