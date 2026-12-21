#pragma once
#include <QObject>
class UniValue;
class RandPayRequest;
class WalletModel;

//Qt NameCoin interface
class QNameCoin: public QObject {//for tr()
    public:
        static bool isMyName(const QString & name, WalletModel* model);
        static bool nameActive(const QString & name);
        static QStringList myNames(WalletModel* model, bool sortByLessParts = true);
        static QStringList myNamesStartingWith(const QString & prefix, WalletModel* model);

        static QString errorToString(UniValue& v);
		static QString toString(const std::exception& e);

		static QString randPayCreateTx(const RandPayRequest & r, QString & error);
};
