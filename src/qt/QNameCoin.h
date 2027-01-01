#pragma once
#include <QObject>
class WalletModel;

//Qt NameCoin interface
class QNameCoin: public QObject {//for tr()
    public:
        static bool isMyName(const QString & name, WalletModel* model);
        static bool nameActive(const QString & name);
        static QStringList myNames(WalletModel* model, bool sortByLessParts = true);
        static QStringList myNamesStartingWith(const QString & prefix, WalletModel* model);
};
