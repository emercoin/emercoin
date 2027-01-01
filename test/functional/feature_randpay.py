#!/usr/bin/env python3
# Copyright (c) 2027 The Emercoin Core developers
# Distributed under the MIT software license, see the accompanying
# file COPYING or http://www.opensource.org/licenses/mit-license.php.
"""RandPay: signing, combining and relaying, for P2WPKH and P2PKH payments.

All challenges have risk 1, so the payer always guesses the address.

- randpay_accept signs and sends a winning tx; it relays through nodes with the standard policy.
- randpay_accept with 4 in flags also signs for an address of the wallet without a challenge, and
  can be repeated for a won tx that was not sent. The expected amount is unknown then, so only
  flags=4 sends. Without 4 it refuses.
- The signature of the randpay input certifies the names in the tx: nobody else can make it, and
  the names cannot be changed after it.
- A tx can also be signed with signrawtransactionwithwallet / signrawtransactionwithkey in any
  order, or separately and merged with combinerawtransaction, and sent by a node without the keys.
- Signing again by a wallet without the payee's key keeps the signature of the randpay input.
- -checkmempool (on by default in regtest) passes with randpay txs in the mempool.
"""

from feature_names import NAMECOIN_TX_VERSION, OP_NAME_NEW, name_script
from test_framework.messages import COIN, COutPoint, CTransaction, CTxIn, CTxOut, FromHex, ToHex
from test_framework.script import CScript
from test_framework.test_framework import BitcoinTestFramework
from test_framework.util import assert_equal, assert_raises_rpc_error, hex_str_to_bytes

RANDPAY_TXID = "ec" * 32
FLAG_P2PKH = 2
FLAG_UNSIGNED = 4
ACCEPT_WALLET_KEY = 4


class RandPayTest(BitcoinTestFramework):
    def set_test_params(self):
        self.num_nodes = 3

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

        self.test_certificates()

        payer, payee = self.nodes[:2]
        self.log.info("Unknown flags are refused")
        for accept_flags in (-1, 8):
            assert_raises_rpc_error(-8, "Invalid flags", payee.randpay_accept, "00", accept_flags)

        self.log.info("A locked wallet does not sign")
        tx = payer.randpay_mktx(self.own_challenge(payee, False)[1], 1)
        payee.encryptwallet("pass")
        assert_raises_rpc_error(-13, "walletpassphrase", payee.randpay_accept, tx, ACCEPT_WALLET_KEY)
        payee.walletpassphrase("pass", 60)
        assert_equal(payee.randpay_accept(tx, ACCEPT_WALLET_KEY)["sent"], True)

    def test_payment(self, flags):
        payer, payee, other = self.nodes

        self.log.info("randpay_accept signs and sends")
        tx = payer.randpay_mktx(payee.randpay_mkchap(1, 1, 600), 1, flags)
        assert_equal(payee.signrawtransactionwithwallet(tx)["complete"], False)
        assert_raises_rpc_error(-26, "randpay", other.sendrawtransaction, tx)
        accepted = payee.randpay_accept(tx, 0)
        assert_equal((accepted["won"], accepted["sent"]), (True, True))

        self.log.info("Payer and payee sign one after the other, in any order")
        address, challenge = self.own_challenge(payee, flags == FLAG_P2PKH)
        raw = payer.randpay_mktx(challenge, 1, flags | FLAG_UNSIGNED)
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
        tx = payer.randpay_mktx(challenge, 1, flags)
        assert_raises_rpc_error(-5, "does not match any available challenge or wallet key", other.randpay_accept, tx, 0)
        for mode in (0, 1, 2, 3):
            assert_raises_rpc_error(-5, "add 4 to flags", payee.randpay_accept, tx, mode)
        for mode in (1, 2, 3):
            accepted = payee.randpay_accept(tx, ACCEPT_WALLET_KEY + mode)
            assert_equal((accepted["won"], accepted["sent"]), (True, False))
        assert_equal(payee.getrawmempool(), [])
        accepted = payee.randpay_accept(tx, ACCEPT_WALLET_KEY)
        assert_equal((accepted["won"], accepted["sent"]), (True, True))
        assert_equal((accepted["risk"], accepted["expected"]), (0, 0))

        self.log.info("randpay_accept can be repeated for a won tx that was not sent")
        tx = payer.randpay_mktx(payee.randpay_mkchap(1, 1, 600), 1, flags)
        not_sent = payee.randpay_accept(tx, 3)
        assert_equal((not_sent["won"], not_sent["sent"], not_sent["risk"]), (True, False, 1))
        repeated = payee.randpay_accept(tx, ACCEPT_WALLET_KEY)
        assert_equal((repeated["won"], repeated["sent"]), (True, True))

        self.sync_all()
        for node in self.nodes:
            assert_equal(set(node.getrawmempool()), {accepted["txid"], repeated["txid"]})
        other.generate(1)
        self.sync_all()
        assert_equal(payer.getrawmempool(), [])
        assert_equal(payee.getreceivedbyaddress(address, 1), 1)

    def test_certificates(self):
        self.log.info("Names certified by the owner of the address in vout[0]")
        payer, issuer, other = self.nodes

        def script(node, address):
            return CScript(hex_str_to_bytes(node.getaddressinfo(address)["scriptPubKey"]))

        issuer_address = issuer.getnewaddress()
        own_script = script(payer, payer.getnewaddress())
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
            assert_equal((show["value"], show["txid"]), ("diploma", accepted["txid"]))


if __name__ == '__main__':
    RandPayTest().main()
