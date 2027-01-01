#include <qt/QNameCoin.h>

#include <QDate>

#include <algorithm>

class WalletModel;

using CNameVal = std::vector<unsigned char>;
std::vector<CNameVal> NameCoin_myNames(WalletModel* model);
bool NameActive(const CNameVal& name, int currentBlockHeight = -1);
CNameVal toCNameVal(const std::string & s);
bool NameCoin_isMyName(const CNameVal & name, WalletModel* model);
CNameVal toCNameVal(const QString& s) {
	CNameVal ret;
	auto arr = s.toUtf8();
	for(char c: arr)
		ret.push_back(c);
	return ret;
}

bool QNameCoin::isMyName(const QString & name, WalletModel* model) {
    return NameCoin_isMyName(toCNameVal(name), model);
}
bool QNameCoin::nameActive(const QString & name) {
	return NameActive(toCNameVal(name));
}
QString toQString(const CNameVal & v) {
	const unsigned char* start = &v[0];
	return QString::fromUtf8(reinterpret_cast<const char*>(start), v.size());
}
static bool compareByLessParts(const QString& a, const QString& b) {
	int c1 = a.count(':');
	int c2 = b.count(':');
	if(c1<c2)
		return true;
	if(c1>c2)
		return false;
	return a<b;
}
QStringList QNameCoin::myNames(WalletModel* model, bool sortByLessParts) {
    QStringList ret;
    if (!model) return ret;
    std::vector<CNameVal> names = NameCoin_myNames(model);
	for(const auto & name: names) {
		ret << toQString(name);
	}
	if(sortByLessParts) {
		std::sort(ret.begin(), ret.end(), compareByLessParts);
	}
	return ret;
}
QStringList QNameCoin::myNamesStartingWith(const QString & prefix, WalletModel* model) {
	QStringList ret;
    if (!model) return ret;
    for(const auto & s: myNames(model)) {
		if(s.startsWith(prefix))
			ret << s;
	}
	return ret;
}
