#!/usr/bin/env python3
# Copyright (c) 2026 The Emercoin Core developers
# Distributed under the MIT software license, see the accompanying
# file COPYING or http://www.opensource.org/licenses/mit-license.php.
"""Name-value storage (NVS): name_new / name_update / name_delete across nodes.

- A registered name is the same on every node (value, txid, owner, expiry).
- Only the owner can update or delete it; ownership moves with name_update toaddress.
- An active name cannot be registered again; a deleted or expired one can.
- A name lives 175 blocks per rental day; name_update adds its days to the current expiry.
- Name and value length limits.
- Name operations that a block would ignore (not spending the name's last output, name_new on
  an active name) are refused by the mempool; a block that contains one is still valid and
  leaves the name unchanged.
- Non-ASCII text sent as \\uXXXX escapes to a -legacyrpc node is stored as UTF-8, except
  \\u0000-\\u00FF, which stay single bytes.
- One tx may carry several names.
- name_show with a txid reads the value from that tx: past lives of a name, operations that were
  not accepted, mempool; the value can be saved to a file.
- A reorg that disconnects name_new restores the previous life of the name with its exact expiry,
  also when -nameindexchainsize has already cut off the beginning of that life.
- A block disconnected right after it was connected, before the txindex thread has seen it, takes
  its name operations back.
"""

import os

from test_framework.blocktools import add_witness_commitment, create_block, create_coinbase
from test_framework.messages import COIN, COutPoint, CTransaction, CTxIn, CTxOut, FromHex, ToHex
from test_framework.script import CScript, OP_2DROP, OP_DROP
from test_framework.test_framework import BitcoinTestFramework
from test_framework.util import (
    assert_equal,
    assert_greater_than,
    assert_raises_rpc_error,
)

BLOCKS_PER_DAY = 175
NAMECOIN_TX_VERSION = 0x0666
OP_NAME_NEW, OP_NAME_UPDATE, OP_NAME_DELETE = 1, 2, 3


def name_script(op, name, value, dest_script, days=1):
    """Name output script (createNameScript in namecoin.cpp), value of one chunk."""
    if op == OP_NAME_DELETE:
        prefix = CScript([op, OP_DROP, name, OP_DROP])
    else:
        prefix = CScript([op, OP_DROP, name, bytes([days]), OP_2DROP, value, OP_DROP])
    # CScript + bytes would push dest_script as data instead of appending it
    return CScript(bytes(prefix) + bytes(dest_script))
MAX_NAME_LENGTH = 512
MAX_VALUE_LENGTH = 20 * 1024


class NamesTest(BitcoinTestFramework):
    def set_test_params(self):
        self.num_nodes = 3
        # node 1 keeps a short name history
        # node 2 decodes JSON-RPC requests the json_spirit way (the emercoind default)
        self.extra_args = [['-namefileio=1'], ['-nameindexchainsize=3'], ['-legacyrpc=1']]

    def skip_test_if_missing_module(self):
        self.skip_if_no_wallet()

    def mine(self, node, blocks=1):
        self.sync_all()
        node.generate(blocks)
        self.sync_all()

    def assert_name(self, name, **expected):
        """The name looks the same on every node."""
        shows = [node.name_show(name) for node in self.nodes]
        for show in shows:
            assert_equal(show, shows[0])
        for key, value in expected.items():
            assert_equal(shows[0][key], value)
        return shows[0]

    def run_test(self):
        node0, node1, node2 = self.nodes

        self.log.info("name_new registers a name on every node")
        txid = node0.name_new("test:alpha", "v1", 1)
        self.mine(node0)
        height = node0.getblockcount()
        show = self.assert_name("test:alpha", value="v1", txid=txid)
        assert node0.getaddressinfo(show["address"])["ismine"]
        assert not node1.getaddressinfo(show["address"])["ismine"]
        assert_equal(show["expires_at"], height + BLOCKS_PER_DAY)
        assert "expired" not in show and "deleted" not in show

        self.log.info("An active name cannot be registered again")
        assert_raises_rpc_error(None, "name_new on an unexpired name", node1.name_new, "test:alpha", "x", 1)
        assert_raises_rpc_error(None, "name_new on an unexpired name", node0.name_new, "test:alpha", "x", 1)

        self.log.info("Only the owner can update a name")
        assert_raises_rpc_error(None, "prev name tx is not yours", node1.name_update, "test:alpha", "stolen", 1)
        expires_at = show["expires_at"]
        txid2 = node0.name_update("test:alpha", "v2", 2)
        self.log.info("A name with a pending operation cannot be changed until it is mined")
        assert_raises_rpc_error(None, "pending operations on that name", node0.name_update, "test:alpha", "v3", 1)
        self.mine(node1)
        show = self.assert_name("test:alpha", value="v2", txid=txid2)
        assert_equal(show["expires_at"], expires_at + 2 * BLOCKS_PER_DAY)
        history = node0.name_history("test:alpha")
        assert_equal([op["value"] for op in history], ["v1", "v2"])

        self.log.info("name_update to another address transfers the name")
        new_owner = node1.getnewaddress()
        node0.name_update("test:alpha", "v3", 1, new_owner)
        self.mine(node0)
        self.assert_name("test:alpha", value="v3", address=new_owner)
        assert_raises_rpc_error(None, "prev name tx is not yours", node0.name_update, "test:alpha", "back", 1)
        node1.name_update("test:alpha", "v4", 1)
        self.mine(node0)
        show = self.assert_name("test:alpha", value="v4")
        assert node1.getaddressinfo(show["address"])["ismine"]  # the wallet moves it to a fresh address of its own

        self.log.info("name_delete by the owner; a deleted name can be registered again")
        assert_raises_rpc_error(None, "prev name tx is not yours", node0.name_delete, "test:alpha")
        node1.name_delete("test:alpha")
        self.mine(node0)
        self.assert_name("test:alpha", deleted=True)
        assert_raises_rpc_error(None, "on an inactive name", node1.name_update, "test:alpha", "v5", 1)
        txid = node0.name_new("test:alpha", "reborn", 1)
        self.mine(node0)
        show = self.assert_name("test:alpha", value="reborn", txid=txid)
        assert node0.getaddressinfo(show["address"])["ismine"]

        self.log.info("A name expires %d blocks per rental day after registration" % BLOCKS_PER_DAY)
        node0.name_new("test:short", "brief", 1)
        self.mine(node0)
        expires_at = self.assert_name("test:short")["expires_at"]
        node0.generate(expires_at - node0.getblockcount())
        self.sync_all()
        show = self.assert_name("test:short", value="brief", expires_in=0)
        assert show.get("expired")
        assert_raises_rpc_error(None, "name_new on an unexpired name", node1.name_new, "test:short", "mine now", 1)
        self.mine(node0)
        assert_greater_than(0, self.assert_name("test:short")["expires_in"])
        assert_raises_rpc_error(None, "on an inactive name", node0.name_update, "test:short", "late", 1)
        node1.name_new("test:short", "mine now", 1)
        self.mine(node0)
        show = self.assert_name("test:short", value="mine now")
        assert node1.getaddressinfo(show["address"])["ismine"]

        self.log.info("Name and value length limits")
        node0.name_new("n" * MAX_NAME_LENGTH, "v" * MAX_VALUE_LENGTH, 1)
        self.mine(node0)
        assert_equal(len(self.assert_name("n" * MAX_NAME_LENGTH)["value"]), MAX_VALUE_LENGTH)
        assert_raises_rpc_error(None, None, node0.name_new, "n" * (MAX_NAME_LENGTH + 1), "v", 1)
        assert_raises_rpc_error(None, None, node0.name_new, "test:big", "v" * (MAX_VALUE_LENGTH + 1), 1)
        assert_raises_rpc_error(None, "value must not be empty", node0.name_new, "test:empty", "", 1)

        self.log.info("Name operations a block would ignore are refused by the mempool")
        node0.name_new("test:mempool", "owner", 1)
        self.mine(node0)
        for op, value in [(OP_NAME_UPDATE, b"other"), (OP_NAME_DELETE, b""), (OP_NAME_NEW, b"other")]:
            tx = self.raw_name_tx(node1, op, b"test:mempool", value)
            assert_raises_rpc_error(-26, "bad-name-op", node1.sendrawtransaction, tx)
        assert_equal(node1.getrawmempool(), [])
        node0.name_update("test:mempool", "owner 2", 1)
        self.mine(node0)
        self.assert_name("test:mempool", value="owner 2")

        self.log.info("A block containing such an operation is valid; the name does not change")
        tx = FromHex(CTransaction(), self.raw_name_tx(node1, OP_NAME_UPDATE, b"test:mempool", b"other"))
        tip = node0.getblock(node0.getbestblockhash())
        block_time = max(tip["time"] + 1, tx.nTime)  # no tx may be younger than its block
        block = create_block(int(tip["hash"], 16), create_coinbase(tip["height"] + 1), block_time)
        block.vtx.append(tx)
        add_witness_commitment(block)  # the wallet may have funded the tx from a segwit output
        block.solve()
        assert_equal(node0.submitblock(ToHex(block)), None)
        self.sync_all()
        assert_equal(node1.getbestblockhash(), block.hash)
        show = self.assert_name("test:mempool", value="owner 2")
        assert node0.getaddressinfo(show["address"])["ismine"]

        self.log.info("Non-ASCII text sent as \\uXXXX escapes to a -legacyrpc node is stored as UTF-8")
        name, value = "test:имя", "значение 😀 €"
        # AuthServiceProxy sends json.dumps(ensure_ascii=True): every non-ASCII character as \\uXXXX
        node2.name_new(name, value, 1)
        self.mine(node0)
        show = node0.name_show(name, "hex")
        assert_equal(bytes.fromhex(show["value"]), value.encode())
        assert_equal(node1.name_show(name)["value"], value)
        assert_equal(node0.name_show(name)["name"], name)
        # \u0000-\u00FF stay single bytes in legacy mode (the json_spirit convention for binary
        # values), so Latin-1 text sent escaped is not UTF-8: this also proves node 2 is legacy
        node2.name_new("test:latin", "\u00e9", 1)
        self.mine(node0)
        assert_equal(node0.name_show("test:latin", "hex")["value"], "e9")

        self.log.info("One tx may carry several names (name_updatemany)")
        node0.name_updatemany([{"NEW": "test:multi1", "value": "m1", "days": 1},
                               {"NEW": "test:multi2", "value": "m2", "days": 1}])
        self.mine(node0)
        show1 = self.assert_name("test:multi1", value="m1")
        show2 = self.assert_name("test:multi2", value="m2")
        assert_equal(show1["txid"], show2["txid"])

        self.log.info("name_show with a txid: values from past lives of a name")
        ops = node0.name_history("test:alpha", True)
        assert_equal([op.get("value") for op in ops], ["v1", "v2", "v3", "v4", None, "reborn"])
        for op in ops:
            if op["operation"] == "name_delete":
                assert_raises_rpc_error(-8, "there is no value", node0.name_show, "test:alpha", "", "", op["txid"])
                continue
            old = node0.name_show("test:alpha", "", "", op["txid"])
            for key in ["value", "txid", "address", "vout", "time", "operation", "height"]:
                assert_equal(old[key], op[key])
            assert "expires_in" not in old and "expires_at" not in old
        first = ops[0]["txid"]
        assert_equal(node0.name_show("test:alpha", "hex", "", first)["value"], b"v1".hex())
        assert_equal(node0.name_show(name="test:alpha", txid=first)["value"], "v1")  # skipped arguments are null
        assert_equal(node2.name_show("test:alpha", "", "", first)["value"], "v1")
        assert_equal(node0.name_show("test:alpha", "", "", "")["value"], "reborn")  # empty: the latest value
        brief = node0.name_history("test:short", True)[0]["txid"]
        assert_equal(node0.name_show("test:short", "", "", brief)["value"], "brief")  # expired, then taken over

        self.log.info("name_show with a txid: the name is picked out of a multi-name tx")
        assert_equal(node0.name_show("test:multi1", "", "", show1["txid"])["value"], "m1")
        assert_equal(node0.name_show("test:multi2", "", "", show1["txid"])["value"], "m2")

        self.log.info("name_show with a txid: an operation that was mined but not accepted")
        tx.rehash()
        assert tx.hash not in [op["txid"] for op in node0.name_history("test:mempool", True)]
        refused = node0.name_show("test:mempool", "", "", tx.hash)
        assert_equal(refused["value"], "other")
        assert_equal(refused["height"], tip["height"] + 1)

        self.log.info("name_show with a txid: a mempool tx has no height")
        txid = node0.name_new("test:pending", "soon", 1)
        pending = node0.name_show("test:pending", "", "", txid)
        assert_equal(pending["value"], "soon")
        assert "height" not in pending
        self.mine(node0)

        self.log.info("name_show with a txid: errors")
        assert_raises_rpc_error(-5, "no operation on this name", node0.name_show, "test:alpha", "", "", brief)
        coinbase = node0.getblock(node0.getblockhash(1))["tx"][0]
        assert_raises_rpc_error(-5, "no operation on this name", node0.name_show, "test:alpha", "", "", coinbase)
        assert_raises_rpc_error(-5, "No such transaction", node0.name_show, "test:alpha", "", "", "11" * 32)
        assert_raises_rpc_error(-8, "txid must be of length 64", node0.name_show, "test:alpha", "", "", "1234")

        self.log.info("name_show saves the value to a file")
        path = os.path.join(self.options.tmpdir, "value.bin")
        for args, value in [([], b"reborn"), ([first], b"v1")]:
            node0.name_show("test:alpha", "file", path, *args)
            with open(path, "rb") as f:
                assert_equal(f.read(), value)
        os.remove(path)
        node0.name_show("test:alpha", "hex", path)  # filepath is ignored for other value types
        assert not os.path.exists(path)
        assert_raises_rpc_error(-8, "needs a filepath", node0.name_show, "test:alpha", "file")
        assert_raises_rpc_error(None, "Failed to open file", node0.name_show, "test:alpha", "file", self.options.tmpdir)
        if os.path.exists("/dev/full"):
            assert_raises_rpc_error(-1, "Failed to write", node0.name_show, "test:alpha", "file", "/dev/full")
        assert_raises_rpc_error(None, "File operations disabled", node1.name_show, "test:alpha", "file", path)

        self.log.info("Reorg over a name_new, the previous life of the name expired and is cut off")
        self.make_life("test:cut1")
        old = node0.name_show("test:cut1")
        node0.generate(old["expires_at"] - node0.getblockcount() + 1)
        self.sync_all()
        old = node0.name_show("test:cut1")
        assert old["expired"]
        node0.name_new("test:cut1", "new life", 1)
        self.mine(node0)
        new = self.assert_name("test:cut1", value="new life")
        assert_equal([op["value"] for op in node1.name_history("test:cut1", True)], ["u1", "u2", "new life"])
        new_block = node1.getbestblockhash()
        node1.invalidateblock(new_block)
        assert_equal(node1.name_show("test:cut1"), old)
        node1.reconsiderblock(new_block)
        self.sync_blocks()
        assert_equal(node1.name_show("test:cut1"), new)

        self.log.info("Reorg over name_delete + name_new, the deleted life is cut off")
        self.make_life("test:cut2")
        old = node0.name_show("test:cut2")
        node0.name_delete("test:cut2")
        self.mine(node0)
        delete_block = node0.getbestblockhash()
        node0.name_new("test:cut2", "new life", 1)
        self.mine(node0)
        new = self.assert_name("test:cut2", value="new life")
        assert_equal([op["operation"] for op in node1.name_history("test:cut2", True)],
                     ["name_update", "name_delete", "name_new"])
        node1.invalidateblock(node1.getbestblockhash())
        assert node1.name_show("test:cut2")["deleted"]
        node1.invalidateblock(delete_block)
        assert_equal(node1.name_show("test:cut2"), old)
        node1.reconsiderblock(delete_block)
        self.sync_blocks()
        assert_equal(node1.name_show("test:cut2"), new)

        self.test_immediate_reorg()

    def test_immediate_reorg(self):
        node0 = self.nodes[0]
        self.log.info("Reorg right after a block is connected, txindex may lag behind")
        node0.name_new("test:race", "v", 1)
        self.mine(node0)
        address = node0.getnewaddress()
        for i in range(40):
            old = node0.name_show("test:race")
            node0.name_update("test:race", "a%d" % i, 1)
            block = node0.generate(1)[0]
            node0.syncwithvalidationinterfacequeue()
            node0.name_update("test:race", "b%d" % i, 1)
            # one batch: no round trip between the two calls
            node0.batch([node0.generatetoaddress.get_request(1, address), node0.invalidateblock.get_request(block)])
            assert_equal(node0.name_show("test:race"), old)
            node0.reconsiderblock(block)
            node0.syncwithvalidationinterfacequeue()
            assert_equal(node0.name_show("test:race")["value"], "b%d" % i)
        self.sync_all()
        self.assert_name("test:race", value="b39")

    def make_life(self, name):
        """name_new and two updates in separate blocks, 1 + 2 + 3 days."""
        node0 = self.nodes[0]
        node0.name_new(name, "new", 1)
        self.mine(node0)
        for value, days in [("u1", 2), ("u2", 3)]:
            node0.name_update(name, value, days)
            self.mine(node0)

    def raw_name_tx(self, node, op, name, value):
        """A name tx funded and signed by `node` that does not spend the name's output."""
        utxo = next(u for u in node.listunspent() if u["amount"] >= 1)
        dest = CScript(bytes.fromhex(node.getaddressinfo(node.getnewaddress("", "legacy"))["scriptPubKey"]))
        tx = CTransaction()
        tx.nVersion = NAMECOIN_TX_VERSION
        tx.vin = [CTxIn(COutPoint(int(utxo["txid"], 16), utxo["vout"]))]
        amount = int(round(utxo["amount"] * COIN))
        tx.vout = [CTxOut(COIN // 100, name_script(op, name, value, dest)), CTxOut(amount - 2 * (COIN // 100), dest)]
        signed = node.signrawtransactionwithwallet(ToHex(tx))
        assert signed["complete"]
        return signed["hex"]


if __name__ == '__main__':
    NamesTest().main()
