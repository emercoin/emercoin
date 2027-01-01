#!/usr/bin/env python3
# Copyright (c) 2027 The Emercoin Core developers
# Distributed under the MIT software license, see the accompanying
# file COPYING or http://www.opensource.org/licenses/mit-license.php.
"""RandPay: signing, combining and relaying, for P2WPKH and P2PKH payments.

All challenges have risk 1, so the payer always guesses the address.

- randpay_accept signs and sends a winning tx; it relays through nodes with the standard policy.
- randpay_accept with 4 in flags also signs for an address of the wallet without a challenge, and
  can be repeated for a won tx that was not sent. Without 4 it refuses.
- Mode 3 of randpay_accept is a dry run: it can be repeated, and changes neither the challenge
  nor the wallet.
- The amount argument of randpay_accept overrides the amount of the challenge in the modes "exact
  or more" and "exact only"; without a challenge these modes require it.
- The signature of the randpay input certifies the names in the tx: nobody else can make it, and
  the names cannot be changed after it.
- randpay_accept signs nothing but the randpay input: it refuses a tx that also spends a coin or a
  name of the payee, and the signature of the randpay input does not fit another input.
- A tx can also be signed with signrawtransactionwithwallet / signrawtransactionwithkey in any
  order, or separately and merged with combinerawtransaction, and sent by a node without the keys.
- Signing again by a wallet without the payee's key keeps the signature of the randpay input.
- -checkmempool (on by default in regtest) passes with randpay txs in the mempool.
"""

from feature_names import NAMECOIN_TX_VERSION, OP_NAME_NEW, OP_NAME_UPDATE, name_script
from test_framework.messages import COIN, COutPoint, CTransaction, CTxIn, CTxOut, FromHex, ToHex
from test_framework.script import CScript
from test_framework.test_framework import BitcoinTestFramework
from test_framework.util import assert_equal, assert_raises_rpc_error, hex_str_to_bytes

LOCK_TIME = 600  # randpay_mktx: keep the coins of one tx from being used in the next ones
RANDPAY_TXID = "ec" * 32
FLAG_P2PKH = 2
FLAG_UNSIGNED = 4
EXACT_OR_MORE, EXACT_ONLY, DRY_RUN = 1, 2, 3
ACCEPT_WALLET_KEY = 4


class RandPayTest(BitcoinTestFramework):
    def set_test_params(self):
        self.num_nodes = 3
        self.extra_args = [['-whitelist=noban@127.0.0.1']] * 3  # relay txs without delay

    def skip_test_if_missing_module(self):
        self.skip_if_no_wallet()

    def randpay_in(self, tx_hex):
        """The randpay input of a tx: (scriptSig, witness)"""
        vin = [v for v in self.nodes[2].decoderawtransaction(tx_hex)["vin"] if v["txid"] == RANDPAY_TXID]
        assert_equal(len(vin), 1)
        return vin[0]["scriptSig"]["hex"], vin[0].get("txinwitness", [])

    def own_challenge(self, node, p2pkh):
        """Challenge with risk 1 for an address of the node's wallet."""
        address = node.getnewaddress("", "legacy" if p2pkh else "bech32")
        script = node.getaddressinfo(address)["scriptPubKey"]
        key_id = hex_str_to_bytes(script[6:46] if p2pkh else script[4:44])
        return address, "1.0:1:" + key_id[::-1].hex()

    def run_test(self):
        for flags in (0, FLAG_P2PKH):
            self.log.info("Payments to %s", "P2PKH" if flags else "P2WPKH")
            self.test_payment(flags)

        for address_type in ("legacy", "bech32"):
            self.test_theft(address_type)

        self.test_certificates()
        self.test_amount()

        payer, payee = self.nodes[:2]
        self.log.info("Unknown flags are refused")
        for accept_flags in (-1, 8):
            assert_raises_rpc_error(-8, "Invalid flags", payee.randpay_accept, "00", accept_flags)
        for amount in (0, -1):
            assert_raises_rpc_error(None, "mount", payee.randpay_accept, "00", 0, amount)

        self.log.info("A locked wallet does not sign")
        tx = payer.randpay_mktx(self.own_challenge(payee, False)[1], LOCK_TIME)
        payee.encryptwallet("pass")
        assert_raises_rpc_error(-13, "walletpassphrase", payee.randpay_accept, tx, ACCEPT_WALLET_KEY)
        payee.walletpassphrase("pass", 60)
        assert_equal(payee.randpay_accept(tx, ACCEPT_WALLET_KEY)["sent"], True)

    def test_payment(self, flags):
        payer, payee, other = self.nodes

        self.log.info("randpay_accept signs and sends")
        tx = payer.randpay_mktx(payee.randpay_mkchap(1, 1, 600), LOCK_TIME, flags)
        assert_equal(payee.signrawtransactionwithwallet(tx)["complete"], False)
        assert_raises_rpc_error(-26, "randpay", other.sendrawtransaction, tx)
        accepted = payee.randpay_accept(tx, 0)
        assert_equal((accepted["won"], accepted["sent"]), (True, True))

        self.log.info("Payer and payee sign one after the other, in any order")
        address, challenge = self.own_challenge(payee, flags == FLAG_P2PKH)
        raw = payer.randpay_mktx(challenge, LOCK_TIME, flags | FLAG_UNSIGNED)
        by_payer = payer.signrawtransactionwithwallet(raw)
        by_payee = payee.signrawtransactionwithwallet(raw)
        assert_equal((by_payer["complete"], by_payee["complete"]), (False, False))
        assert_equal(self.randpay_in(by_payer["hex"]), ("", []))
        signature = self.randpay_in(by_payee["hex"])
        assert signature != ("", [])

        signed = payee.signrawtransactionwithwallet(by_payer["hex"])
        assert_equal(signed["complete"], True)
        for result in (
                payer.signrawtransactionwithwallet(by_payee["hex"]),
                other.signrawtransactionwithkey(by_payer["hex"], [payee.dumpprivkey(address)]),
                payer.signrawtransactionwithwallet(signed["hex"]),
                other.signrawtransactionwithwallet(signed["hex"])):
            assert_equal(result, signed)

        self.log.info("combinerawtransaction merges the signatures in any order")
        assert_equal(other.combinerawtransaction([by_payer["hex"], by_payee["hex"]]), signed["hex"])
        assert_equal(other.combinerawtransaction([by_payee["hex"], by_payer["hex"]]), signed["hex"])

        self.log.info("A node without the keys sends the tx, every node relays and accepts it")
        txid = other.sendrawtransaction(signed["hex"])
        self.sync_all()
        for node in self.nodes:
            assert_equal(set(node.getrawmempool()), {accepted["txid"], txid})
        other.generate(1)
        self.sync_all()
        assert_equal(payer.getrawmempool(), [])
        assert_equal(payee.getreceivedbyaddress(address, 1), 1)

        self.log.info("randpay_accept signs for a wallet address without a challenge")
        address, challenge = self.own_challenge(payee, flags == FLAG_P2PKH)
        tx = payer.randpay_mktx(challenge, LOCK_TIME, flags)
        assert_raises_rpc_error(-5, "does not match any available challenge or wallet key", other.randpay_accept, tx, 0)
        for mode in (0, 1, 2, 3):
            assert_raises_rpc_error(-5, "add 4 to flags", payee.randpay_accept, tx, mode)
        for mode in (EXACT_OR_MORE, EXACT_ONLY):
            assert_raises_rpc_error(-8, "set the amount argument", payee.randpay_accept, tx, ACCEPT_WALLET_KEY + mode)
        for mode, amount in ((EXACT_OR_MORE, 1.1), (EXACT_ONLY, 0.9), (EXACT_ONLY, 1.1), (DRY_RUN, None), (DRY_RUN, 1)):
            accepted = payee.randpay_accept(tx, ACCEPT_WALLET_KEY + mode, amount)
            assert_equal((accepted["won"], accepted["sent"], accepted["amount"]), (True, False, 1))
            assert_equal(float(accepted["expected"]), amount or 0)
        assert_equal(payee.getrawmempool(), [])
        accepted = payee.randpay_accept(tx, ACCEPT_WALLET_KEY)
        assert_equal((accepted["won"], accepted["sent"]), (True, True))
        assert_equal((accepted["risk"], accepted["expected"]), (0, 0))

        self.log.info("Dry run")
        tx = payer.randpay_mktx(payee.randpay_mkchap(1, 1, 600), LOCK_TIME, flags)
        pay_address = other.decoderawtransaction(tx)["vout"][0]["scriptPubKey"]["addresses"][0]
        for _ in range(2):
            dry = payee.randpay_accept(tx, DRY_RUN)
            assert_equal((dry["won"], dry["sent"], dry["risk"], dry["expected"]), (True, False, 1, 1))
            assert_equal(payee.getaddressinfo(pay_address)["ismine"], False)
        real = payee.randpay_accept(tx, EXACT_ONLY)
        assert_equal(real, dict(dry, sent=True))
        assert_equal(payee.getaddressinfo(pay_address)["ismine"], True)

        lost = payer.randpay_mktx(payee.randpay_mkchap(1, 1000000, 600), LOCK_TIME, flags)
        for mode in (DRY_RUN, DRY_RUN, 0):
            assert_equal(payee.randpay_accept(lost, mode)["won"], False)
        assert_raises_rpc_error(-5, "does not match any available challenge", payee.randpay_accept, lost, DRY_RUN)

        self.log.info("randpay_accept can be repeated for a won tx that was not sent")
        tx = payer.randpay_mktx(payee.randpay_mkchap(1, 1, 600), LOCK_TIME, flags)
        not_sent = payee.randpay_accept(tx, EXACT_OR_MORE, 2)
        assert_equal((not_sent["won"], not_sent["sent"], not_sent["risk"]), (True, False, 1))
        repeated = payee.randpay_accept(tx, ACCEPT_WALLET_KEY)
        assert_equal((repeated["won"], repeated["sent"]), (True, True))

        self.sync_all()
        for node in self.nodes:
            assert_equal(set(node.getrawmempool()), {accepted["txid"], real["txid"], repeated["txid"]})
        other.generate(1)
        self.sync_all()
        assert_equal(payer.getrawmempool(), [])
        assert_equal(payee.getreceivedbyaddress(address, 1), 1)

    def test_theft(self, address_type):
        """A payer slips a coin or a name of the payee into the tx to be accepted."""
        self.log.info("randpay_accept does not sign away coins and names, address type %s", address_type)
        thief, victim, other = self.nodes

        def script(node, address):
            return CScript(hex_str_to_bytes(node.getaddressinfo(address)["scriptPubKey"]))

        # the coin, the name and the payment use one address, so the wallet has the key for all of them
        address = victim.getnewaddress("", address_type)
        name = "victim:" + address_type
        coin_txid = thief.sendtoaddress(address, 50)
        self.sync_all()
        other.generate(1)
        self.sync_all()
        victim.name_new(name, "mine", 10, address)
        self.sync_all()
        other.generate(1)
        self.sync_all()
        coin = next(u for u in victim.listunspent() if u["txid"] == coin_txid)
        show = victim.name_show(name)
        assert_equal(show["address"], address)
        thief_script = script(thief, thief.getnewaddress())

        def theft(version, stolen, output, order, pay_script):
            """A tx signed by the thief; order of inputs: t - thief's coin, r - randpay, v - victim's"""
            utxo = next(u for u in thief.listunspent() if u["amount"] > 100)
            vin = {"t": (utxo["txid"], utxo["vout"]), "r": (RANDPAY_TXID, 0), "v": stolen}
            tx = CTransaction()
            tx.nVersion = version
            tx.vin = [CTxIn(COutPoint(int(vin[i][0], 16), vin[i][1])) for i in order]
            tx.vout = [CTxOut(COIN, pay_script), output, CTxOut(int(utxo["amount"] * COIN) - 20 * COIN, thief_script)]
            return thief.signrawtransactionwithwallet(ToHex(tx))["hex"]

        coin_theft = (2, (coin_txid, coin["vout"]), CTxOut(49 * COIN, thief_script))
        stolen_name = CTxOut(COIN // 100, name_script(OP_NAME_UPDATE, name.encode(), b"stolen", thief_script))
        name_theft = (NAMECOIN_TX_VERSION, (show["txid"], show["vout"]), stolen_name)
        won_script = CScript(hex_str_to_bytes(thief.decoderawtransaction(thief.randpay_mktx(
            victim.randpay_mkchap(1, 1, 600), LOCK_TIME, FLAG_P2PKH))["vout"][0]["scriptPubKey"]["hex"]))

        for kind in (coin_theft, name_theft):
            for order in ("tvr", "trv", "vrt", "rvt"):
                tx = theft(*kind, order, script(victim, address))
                # the tx lacks only the victim's signatures: with them it is valid
                signed = victim.signrawtransactionwithwallet(tx)
                assert_equal(signed["complete"], True)
                assert_equal(other.testmempoolaccept([signed["hex"]], 0)[0]["allowed"], True)
                for flags in (0, ACCEPT_WALLET_KEY, ACCEPT_WALLET_KEY + DRY_RUN):
                    assert_raises_rpc_error(-26, "script-verify-flag", victim.randpay_accept, tx, flags)
                # the same with an address of a challenge
                tx = theft(*kind, order, won_script)
                assert_raises_rpc_error(-26, "script-verify-flag", victim.randpay_accept, tx)

                # the signature of the randpay input does not fit the victim's input
                forged = FromHex(CTransaction(), signed["hex"])
                v, r = order.index("v"), order.index("r")
                forged.vin[v].scriptSig = forged.vin[r].scriptSig
                if forged.wit.vtxinwit:
                    forged.wit.vtxinwit[v] = forged.wit.vtxinwit[r]
                result = other.testmempoolaccept([ToHex(forged)], 0)[0]
                assert_equal(result["allowed"], False)
                assert "script-verify-flag" in result["reject-reason"], result

        # an update that does not spend the name is refused even if everything is signed
        tx = FromHex(CTransaction(), theft(*name_theft, "tvr", script(victim, address)))
        del tx.vin[1]
        tx = thief.signrawtransactionwithwallet(ToHex(tx))["hex"]
        assert_raises_rpc_error(-26, "bad-name-op", victim.randpay_accept, tx, ACCEPT_WALLET_KEY)

        self.sync_all()
        assert_equal(other.getrawmempool(), [])
        assert victim.gettxout(coin_txid, coin["vout"]) is not None
        assert_equal(victim.name_show(name), show)

    def test_certificates(self):
        self.log.info("Names certified by the owner of the address in vout[0]")
        payer, issuer, other = self.nodes

        def script(node, address):
            return CScript(hex_str_to_bytes(node.getaddressinfo(address)["scriptPubKey"]))

        issuer_address = issuer.getnewaddress()
        owner_address = payer.getnewaddress()
        own_script = script(payer, owner_address)
        names = ["cert:1", "cert:2", "cert:3"]
        utxo = next(u for u in payer.listunspent() if u["amount"] > 100)
        tx = CTransaction()
        tx.nVersion = NAMECOIN_TX_VERSION
        tx.vin = [CTxIn(COutPoint(int(utxo["txid"], 16), utxo["vout"])), CTxIn(COutPoint(int(RANDPAY_TXID, 16), 0))]
        tx.vout = [CTxOut(COIN, script(issuer, issuer_address))]
        tx.vout += [CTxOut(COIN // 100, name_script(OP_NAME_NEW, name.encode(), b"diploma", own_script)) for name in names]
        tx.vout.append(CTxOut(int(utxo["amount"] * COIN) - 20 * COIN, own_script))
        request = payer.signrawtransactionwithwallet(ToHex(tx))["hex"]

        assert_raises_rpc_error(-26, "randpay", other.sendrawtransaction, request)
        assert_raises_rpc_error(-5, "add 4 to flags", issuer.randpay_accept, request)

        # the payer changes a name after the issuer has signed
        changed = FromHex(CTransaction(), issuer.signrawtransactionwithwallet(request)["hex"])
        changed.vout[1].scriptPubKey = name_script(OP_NAME_NEW, b"cert:1", b"forgery", own_script)
        changed = payer.signrawtransactionwithwallet(ToHex(changed))
        assert_equal(changed["complete"], False)
        assert_raises_rpc_error(-26, "randpay", other.sendrawtransaction, changed["hex"])

        accepted = issuer.randpay_accept(request, ACCEPT_WALLET_KEY)
        assert_equal(accepted["sent"], True)
        self.sync_all()
        other.generate(1)
        self.sync_all()
        for name in names:
            show = other.name_show(name)
            assert_equal((show["value"], show["txid"], show["address"]), ("diploma", accepted["txid"], owner_address))

    def test_amount(self):
        payer, payee, other = self.nodes
        sent = []

        def check(tx, flags, amount, expected, is_sent):
            accepted = payee.randpay_accept(tx, flags, amount)
            assert_equal((accepted["won"], accepted["sent"], accepted["expected"]), (True, is_sent, expected))
            if is_sent:
                sent.append(accepted["txid"])

        self.log.info("The amount argument overrides the amount of the challenge")
        for mode, amount, expected, is_sent in (
                (EXACT_OR_MORE, None, 1, True),
                (EXACT_OR_MORE, 2, 2, False),
                (EXACT_ONLY, 1, 1, True),
                (EXACT_ONLY, 2, 2, False)):
            check(payer.randpay_mktx(payee.randpay_mkchap(1, 1, 600), LOCK_TIME), mode, amount, expected, is_sent)
        # the payer pays less than requested, the payee agrees
        chap = payee.randpay_mkchap(2, 1, 600)
        cheaper = payer.randpay_mktx("1" + chap[chap.index(":"):], LOCK_TIME)
        check(cheaper, EXACT_OR_MORE, 1, 1, True)

        self.log.info("A notary signs with the wallet key if the fee is paid")
        for mode, amount in ((EXACT_OR_MORE, 1), (EXACT_ONLY, 1)):
            tx = payer.randpay_mktx(self.own_challenge(payee, False)[1], LOCK_TIME)
            check(tx, ACCEPT_WALLET_KEY + DRY_RUN, None, 0, False)
            check(tx, ACCEPT_WALLET_KEY + mode, 2, 2, False)
            check(tx, ACCEPT_WALLET_KEY + mode, amount, amount, True)

        self.log.info("The amount is also checked for a tx signed before")
        tx = payer.randpay_mktx(self.own_challenge(payee, False)[1], LOCK_TIME)
        tx = payee.signrawtransactionwithwallet(tx)["hex"]
        check(tx, EXACT_OR_MORE, 2, 2, False)
        check(tx, EXACT_OR_MORE, None, 0, True)

        self.sync_all()
        assert_equal(set(other.getrawmempool()), set(sent))
        other.generate(1)
        self.sync_all()
        assert_equal(other.getrawmempool(), [])


if __name__ == '__main__':
    RandPayTest().main()
