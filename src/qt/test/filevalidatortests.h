// Copyright (c) 2026 The Emercoin Core developers
// Distributed under the MIT software license, see the accompanying
// file COPYING or http://www.opensource.org/licenses/mit-license.php.

#ifndef BITCOIN_QT_TEST_FILEVALIDATORTESTS_H
#define BITCOIN_QT_TEST_FILEVALIDATORTESTS_H

#include <QObject>
#include <QTest>

class FileValidatorTests : public QObject
{
    Q_OBJECT

private Q_SLOTS:
    void sigLine();
    void trustedList();
    void counts();
    void reportText();
    void age();
};

#endif // BITCOIN_QT_TEST_FILEVALIDATORTESTS_H
