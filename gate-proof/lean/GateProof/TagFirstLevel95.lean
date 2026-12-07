/-
TagFirstLevel95: the candidate with tags over groups, checked first, interleaved, given as its bytes. Written by
`gate-proof/check/tagfirst_instance.py` from the builder; do not edit by hand.

The row of target 95 of `research/tagfirst/levels/levels.json` on the branch `tagfirst-levels` of
veilgets/test-pqsb-stuff, with the published spend leaving at most 2 arrangements.
Built by `ilock.script_of` through `irun.ILock` (research/tagfirst/ilock.py of commit 33dbd7b with this repository's qsb2, the files of tagfirst-import (5de2bce), read from pqai-btc-everything/implementation-app) from the public test label 'tagfirst check'.
Its secrets follow from that label: a test lock, never to be funded.

2,686 bytes, schedule `AlBllCllllf` with joins `224`, 8 positions that ask [54, 59, 59, 59, 59, 59, 59, 59] bytes,
113 commitments, 3 groups. The events are those of `ilock.events`.

`bytes_eq` and `parse_eq` are checked by Lean's kernel, which runs the model's script and the parser of
`TagFirstBytes.lean` on these bytes (`decide +kernel`, no axiom). `ok` is what `tlock_sound` asks of the schedule,
also by the kernel. `sound` is `tag_bytes_chain` for them.
-/
import GateProof.TagFirstCases

namespace Gate

namespace TagFirstLevel95

/-- A hex digit, lower case. -/
def hd (c : Char) : ℕ := if c.toNat ≤ 57 then c.toNat - 48 else c.toNat - 87

/-- Bytes from hex digits, two at a time. -/
def hx : List Char → Bytes
  | a :: b :: rest => UInt8.ofNat (hd a * 16 + hd b) :: hx rest
  | _ => []

def h (s : String) : Bytes := hx s.toList

/-- The lock, as read from the builder. -/
def lock : TLock where
  pool := [
    h "9e493dc9ae52f26f451b402a8d6f88ba544420ef",
    h "d183aab597dda598b17083c978bdfe59e4f25666",
    h "6348564eda11694f2b473d04e2c68f94b197f102",
    h "9b4b2f402c6867aa42b57da127d10a39652b0bfe",
    h "37aac84187d76319994495ff4892a99627394100",
    h "0391b31f3d106ff029d3f964b3104449e2362a6f",
    h "55d3953f5e944ebc487d3ed942f52aeb53290c1a",
    h "309898c8b9360d344a9991e862b0646c6d32fb63",
    h "f92d86133928fa17fc85d6a01891901767a6b035",
    h "4315c4911f214b8c10ca3653881f5e29679bc600",
    h "dc9905c308dd2b3ad1eb2b5ec3cce2f70b0ffe56",
    h "323f1521d54a1093ee30fa2cbb4ad7bd708870fa",
    h "efa67a3872e6d8b027290a2cf7b0c586cc98b5f9",
    h "72095d888eb643b2aeb776669c822380048fc442",
    h "baf39052464230b32e34ba338c9397a78b931f2d",
    h "e080930635526b52713d69bd783a3b71872218e5",
    h "e1d3e7fcc889fb9c18628150309f99c397652bf3",
    h "92ffae6834566bb8c156e1c564ea44d9ced34d11",
    h "d74223098dc70a08ce54569cd4b7ea1667a6392f",
    h "1f40a279cf809903cf98aa192e286a7096bf6d0b",
    h "b225a1a99b378d3a8dc1ddd880de19357a357588",
    h "180a56db54fd91a4b2bd4d24c1317427f1d170fc",
    h "236853546f8ea8ffd31555448f6bfc21e91bc72d",
    h "31b1126d756867a82721ca47495f0f8c5ae547b7",
    h "07e219491d7528c6a5043eeaf108acc0757b5bd9",
    h "658a85b1b8ec92934d83c26b76a2491a1274f8ed",
    h "16ed3925be0a4e093ee15146b14f14c42ecf765c",
    h "5c9c6d2d754aebeb0a4f0bf9668c3ba768c29d79",
    h "9beb3c3a6986c40d18493f3e04ffd996056ccd2a",
    h "308d7d9e23fc320385ff72151cb87408816c4239",
    h "8cc0100c27e3987b71bc79604a013f4634564c21",
    h "dc38f2976ea2ae5a5f906ee985a5ccdd1d724a2f",
    h "602fcbe1a257b80bcbefc13990c206581437cb61",
    h "0b0c96865fc5383f5365ac1233835fc2ecadf692",
    h "5b0e73d8ecc6cd17ec895efe787531ce1cab03d0",
    h "69440a4595eb283a69bc8bf53f5da2828632e244",
    h "b19fa54673bbaad11e0ee11444a32ddcb2c7393f",
    h "40e0479bb0b9192749b62ae709ae08f9c59cece4",
    h "6b644cf3ed390a3679702164984149a087eed3a0",
    h "581041f38a0675a14d009e65f2faa341f92f90bc",
    h "b9b819cc5ca2283ed251470f524017a812a3cb16",
    h "f49b8cb56ab48617547da808824fefe201db5528",
    h "dba8d9e0a27f26a3870589daa060430d7d25375a",
    h "59dc59f7097613b638a559969e3d764f7f28ac61",
    h "7e5b3fdc85f3ce4dc5c0ce31bde770c84232d40a",
    h "4c38237444a5359a6a44a9497abf23e47a442387",
    h "ecd3bd62272c96aa52b2724ec940e9db767afcb3",
    h "2ab20ac565fda94e0633a5a1d3ea24c97990d3c9",
    h "17548d7f65de69bca9e9f67cc1299d83da17ffc1",
    h "a63478ee0085961cc286c9117a3b0aea77e91b64",
    h "0452ed66a567b59b212d638ddbca94f3b2e77749",
    h "75fea8cf27dc1a7f7b6adf23d840cc6909d02c6d",
    h "1428d61df09eb10a5eb4fd12864b27838e9cc155",
    h "42f660de20e6d1f677a8d0e036a96d27dcbabd6f",
    h "e0548ffa96851c48847387151cd5c668f725ee93",
    h "23bf2eb380cd4b1d786a137aab35d78cfc48b996",
    h "03165f2e8ca7b060fba30244fe78a442fcfb5800",
    h "d60c59cf70dbc6604c1a731d70259bff79e6e53e",
    h "8f57fd7c5b137fd9e94315310485833966c8edc8",
    h "1e09e9f6c0d0c6dde4c84f7798d933c50419b342",
    h "012ac70730972ab704ace2dcecd78b88d567d22e",
    h "a3eb2d2ad0977cac59bcfe4965e4cc48c09b6387",
    h "c53110ae1d9764d400b10ea7ae0bd2db6e04463e",
    h "dc5e8c393b2a47137e3737d9184c047f578e10ca",
    h "9a1ffda69a10db4edd9da3af21ab1cca68714a7f",
    h "66a4cb23239af9708e39c7208737e811539e14a3",
    h "79ba8cb1abd682a64363d98ab278013cade760c6",
    h "fa49138bcd942fcd6b9d8ca556d8c6c20823efd3",
    h "b4a92b9d4e2504e93be64f7b80577407dc91e597",
    h "cf1828984bd54944bef5ded112ef004c5b261e01",
    h "9af46d966cbe8e19bf926f8ca3b5df94a4c57167",
    h "dca2dacaabbe59cff1ae37d9904c18202e82fe37",
    h "802ba3ea6c0f194db0a0cb246e6a4ebeba647d46",
    h "0bd18dfefd833b9377404c5393a65176a0bc166d",
    h "39aac239c4a550ed327097b38d748e51c4587c0f",
    h "37833c374ece48ca79ec996273dd6cecf53550a7",
    h "c9d8015ac7dfa1d1539cc6077865a810a2182d33",
    h "7ea87b9decc50455dde439b200b0c9e3bcb17acb",
    h "6de4b67332949f626f9a56f301843f1c59b4376e",
    h "48aa90ec0aea3a9053fea4371f71edc551732532",
    h "0836854880a61208a69f71a5bd6e6ab9d8c329db",
    h "0a6a3c84a2ada80f88fed80eb786c7122b546ecb",
    h "98179f3299b94c934f7ae7d7451470bf21fcc570",
    h "97d7ba24a75bfffa99794018dacf5c71af8f636f",
    h "107a92f85f6bb3de63043bf22a4bf5e0943d4a01",
    h "952928cd73b773a46f0fbb5ebddba5f05a44c35a",
    h "09ad3f21fd4acb369caafd2650781a3c1e2bbbae",
    h "4a0d19e7f7cf0878b39492bb2b0431fb79d48e9c",
    h "39b514660f7607c75652744fea4caf8a94a7700b",
    h "033f9af3dbabf07f67bbbebecfa3175fae6ddc30",
    h "0df0ba8249e8b532ef3f21605c1ed83eecd117f2",
    h "56039826e2b6864ce0d67e83acbc2a5262e705a7",
    h "c867849762f74ffef8c8f87a25c57f95e1f87b2b",
    h "135f9f5deaf5aa5c69311159106d153254daf62d",
    h "3a20782507a216c04bf63262712f86cfb994a235",
    h "58478df300fc3c16bc7233bd413e1690dc93ea01",
    h "f2a9234ef3a90a8ef1fe700571223bbb56f865d7",
    h "7d2ec3dde7e541d5f4ead57ce6b1c777bc0a821f",
    h "4d15ff5a846eaa623542e349db36a58d5a716059",
    h "9270794237ca2681c8b28452bfc12b954010cb24",
    h "e678c55ce9eaeb761cf0cd25854d1c51d75180e0",
    h "38db723c606cd038b318cfd52825711471bac5cb",
    h "72f5dc39ee84f43bc790d9e88e17a4e23baae7b4",
    h "78f802d648ed457589eb1000a20a1339376ac013",
    h "cf46a5f7c62837e72aeb6f50582552ac0a4d6948",
    h "715edf089471577e0460c0694c421428c22ad669",
    h "73664f0981b3152396d6108c2724bb74ba911043",
    h "08063427253e0b570dad80fd32b8b040f2cef9b0",
    h "30dc0815729819189780f6f2e4830bea454879b9",
    h "2bb1e80f3e01c01461d31f503631b7d8ce6dc0a7",
    h "6589678bf30c97a7161776f0c8dfc96c14c1c43e",
    h "23afa8d7ea7f0c243b5ac3fa8e1aef1ceeb3bc35",
    h "93d44bcb79ee22b0676f190c5e0e43adecaf4095"]
  ngroups := 3
  evs := [.grp 0 2 [6, 0], .look 0 1 0, .grp 1 2 [2, 1], .look 1 1 1, .look 1 0 2, .grp 2 4 [5, 4, 3], .look 2 2 3, .look 2 1 4, .look 2 0 5, .look 0 0 6, .free 7]
  gates := [⟨false, 54⟩, ⟨false, 59⟩, ⟨false, 59⟩, ⟨false, 59⟩, ⟨false, 59⟩, ⟨false, 59⟩, ⟨false, 59⟩, ⟨false, 59⟩]
  fresh := h "03fe01a327cf697d6d7da19ed28daef4041a0fbeb352e2e7c72030ea720a5e14d7"

/-- The bytes of the script, as `ilock.script_of` builds them. -/
def script : Bytes := h "149e493dc9ae52f26f451b402a8d6f88ba544420ef14d183aab597dda598b17083c978bdfe59e4f25666146348564eda11694f2b473d04e2c68f94b197f102149b4b2f402c6867aa42b57da127d10a39652b0bfe1437aac84187d76319994495ff4892a99627394100140391b31f3d106ff029d3f964b3104449e2362a6f1455d3953f5e944ebc487d3ed942f52aeb53290c1a14309898c8b9360d344a9991e862b0646c6d32fb6314f92d86133928fa17fc85d6a01891901767a6b035144315c4911f214b8c10ca3653881f5e29679bc60014dc9905c308dd2b3ad1eb2b5ec3cce2f70b0ffe5614323f1521d54a1093ee30fa2cbb4ad7bd708870fa14efa67a3872e6d8b027290a2cf7b0c586cc98b5f91472095d888eb643b2aeb776669c822380048fc44214baf39052464230b32e34ba338c9397a78b931f2d14e080930635526b52713d69bd783a3b71872218e514e1d3e7fcc889fb9c18628150309f99c397652bf31492ffae6834566bb8c156e1c564ea44d9ced34d1114d74223098dc70a08ce54569cd4b7ea1667a6392f141f40a279cf809903cf98aa192e286a7096bf6d0b14b225a1a99b378d3a8dc1ddd880de19357a35758814180a56db54fd91a4b2bd4d24c1317427f1d170fc14236853546f8ea8ffd31555448f6bfc21e91bc72d1431b1126d756867a82721ca47495f0f8c5ae547b71407e219491d7528c6a5043eeaf108acc0757b5bd914658a85b1b8ec92934d83c26b76a2491a1274f8ed1416ed3925be0a4e093ee15146b14f14c42ecf765c145c9c6d2d754aebeb0a4f0bf9668c3ba768c29d79149beb3c3a6986c40d18493f3e04ffd996056ccd2a14308d7d9e23fc320385ff72151cb87408816c4239148cc0100c27e3987b71bc79604a013f4634564c2114dc38f2976ea2ae5a5f906ee985a5ccdd1d724a2f14602fcbe1a257b80bcbefc13990c206581437cb61140b0c96865fc5383f5365ac1233835fc2ecadf692145b0e73d8ecc6cd17ec895efe787531ce1cab03d01469440a4595eb283a69bc8bf53f5da2828632e24414b19fa54673bbaad11e0ee11444a32ddcb2c7393f1440e0479bb0b9192749b62ae709ae08f9c59cece4146b644cf3ed390a3679702164984149a087eed3a014581041f38a0675a14d009e65f2faa341f92f90bc14b9b819cc5ca2283ed251470f524017a812a3cb1614f49b8cb56ab48617547da808824fefe201db552814dba8d9e0a27f26a3870589daa060430d7d25375a1459dc59f7097613b638a559969e3d764f7f28ac61147e5b3fdc85f3ce4dc5c0ce31bde770c84232d40a144c38237444a5359a6a44a9497abf23e47a44238714ecd3bd62272c96aa52b2724ec940e9db767afcb3142ab20ac565fda94e0633a5a1d3ea24c97990d3c91417548d7f65de69bca9e9f67cc1299d83da17ffc114a63478ee0085961cc286c9117a3b0aea77e91b64140452ed66a567b59b212d638ddbca94f3b2e777491475fea8cf27dc1a7f7b6adf23d840cc6909d02c6d141428d61df09eb10a5eb4fd12864b27838e9cc1551442f660de20e6d1f677a8d0e036a96d27dcbabd6f14e0548ffa96851c48847387151cd5c668f725ee931423bf2eb380cd4b1d786a137aab35d78cfc48b9961403165f2e8ca7b060fba30244fe78a442fcfb580014d60c59cf70dbc6604c1a731d70259bff79e6e53e148f57fd7c5b137fd9e94315310485833966c8edc8141e09e9f6c0d0c6dde4c84f7798d933c50419b34214012ac70730972ab704ace2dcecd78b88d567d22e14a3eb2d2ad0977cac59bcfe4965e4cc48c09b638714c53110ae1d9764d400b10ea7ae0bd2db6e04463e14dc5e8c393b2a47137e3737d9184c047f578e10ca149a1ffda69a10db4edd9da3af21ab1cca68714a7f1466a4cb23239af9708e39c7208737e811539e14a31479ba8cb1abd682a64363d98ab278013cade760c614fa49138bcd942fcd6b9d8ca556d8c6c20823efd314b4a92b9d4e2504e93be64f7b80577407dc91e59714cf1828984bd54944bef5ded112ef004c5b261e01149af46d966cbe8e19bf926f8ca3b5df94a4c5716714dca2dacaabbe59cff1ae37d9904c18202e82fe3714802ba3ea6c0f194db0a0cb246e6a4ebeba647d46140bd18dfefd833b9377404c5393a65176a0bc166d1439aac239c4a550ed327097b38d748e51c4587c0f1437833c374ece48ca79ec996273dd6cecf53550a714c9d8015ac7dfa1d1539cc6077865a810a2182d33147ea87b9decc50455dde439b200b0c9e3bcb17acb146de4b67332949f626f9a56f301843f1c59b4376e1448aa90ec0aea3a9053fea4371f71edc551732532140836854880a61208a69f71a5bd6e6ab9d8c329db140a6a3c84a2ada80f88fed80eb786c7122b546ecb1498179f3299b94c934f7ae7d7451470bf21fcc5701497d7ba24a75bfffa99794018dacf5c71af8f636f14107a92f85f6bb3de63043bf22a4bf5e0943d4a0114952928cd73b773a46f0fbb5ebddba5f05a44c35a1409ad3f21fd4acb369caafd2650781a3c1e2bbbae144a0d19e7f7cf0878b39492bb2b0431fb79d48e9c1439b514660f7607c75652744fea4caf8a94a7700b14033f9af3dbabf07f67bbbebecfa3175fae6ddc30140df0ba8249e8b532ef3f21605c1ed83eecd117f21456039826e2b6864ce0d67e83acbc2a5262e705a714c867849762f74ffef8c8f87a25c57f95e1f87b2b14135f9f5deaf5aa5c69311159106d153254daf62d143a20782507a216c04bf63262712f86cfb994a2351458478df300fc3c16bc7233bd413e1690dc93ea0114f2a9234ef3a90a8ef1fe700571223bbb56f865d7147d2ec3dde7e541d5f4ead57ce6b1c777bc0a821f144d15ff5a846eaa623542e349db36a58d5a716059149270794237ca2681c8b28452bfc12b954010cb2414e678c55ce9eaeb761cf0cd25854d1c51d75180e01438db723c606cd038b318cfd52825711471bac5cb1472f5dc39ee84f43bc790d9e88e17a4e23baae7b41478f802d648ed457589eb1000a20a1339376ac01314cf46a5f7c62837e72aeb6f50582552ac0a4d694814715edf089471577e0460c0694c421428c22ad6691473664f0981b3152396d6108c2724bb74ba9110431408063427253e0b570dad80fd32b8b040f2cef9b01430dc0815729819189780f6f2e4830bea454879b9142bb1e80f3e01c01461d31f503631b7d8ce6dc0a7146589678bf30c97a7161776f0c8dfc96c14c1c43e1423afa8d7ea7f0c243b5ac3fa8e1aef1ceeb3bc351493d44bcb79ee22b0676f190c5e0e43adecaf4095028f007a01727a6e94907a029b007aa6887a017279a98801797a01757a6e94907a0297007aa6887a017579a9887a017779a9880283007a017f7a017b7a6f94947a0291007aa6887a017b79a9887a017d79a9887a017f79a9887a02810079a9880283007a7a02840079a9886d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d785379ad53798201368878adabadad785379ad537982013b8878adabadad785379ad537982013b8878adabadad785379ad537982013b8878adabadad785379ad537982013b8878adabadad785379ad537982013b8878adabadad785379ad537982013b8878adabadad785379ad537982013b8878adabadad2103fe01a327cf697d6d7da19ed28daef4041a0fbeb352e2e7c72030ea720a5e14d7ac"

/-- The model writes these bytes. -/
theorem bytes_eq : lock.bytes = script := by decide +kernel

/-- The parser reads these bytes as the model's script. -/
theorem parse_eq : tparse script = some (lock.prefixOps.map IOp.norm, lock.rest.norm) := by
  decide +kernel

/-- What `tlock_sound` asks of the schedule. -/
theorem ok : lock.ok = true := by decide +kernel

/-- Every position is looked up once and every group checked once, as `tag_party` asks. -/
theorem cover : lock.cover = true := by decide +kernel

theorem nodup : lock.pool.Nodup := by decide +kernel

theorem len20 : ∀ c ∈ lock.pool, c.length = 20 := by decide +kernel

theorem chain : ∀ g ∈ lock.gates, g.first = false := by decide +kernel

theorem shape : lock.gates.length = 8 ∧ lock.pool.length = 113 ∧ lock.ngroups = 3 ∧
    lock.evs.length = 11 := by
  decide +kernel

/-- **Every witness that these bytes accept,** for every environment under contract 3's companion and
contracts 5, 7 and 8, and every function `rip` for `OP_RIPEMD160`: the witness by name and one last
item; the walk of `ilock.run` takes every event, each position's opening and each group's tag giving
a different entry of the 113 commitments; every join holds; every gate's four checks hold and
`T` has exactly the gate's length; the last item verifies under the key; the 9 script codes are
pairwise different; and gate `i` takes the places `i` and `i + 1`. -/
theorem sound {n : ℕ} [Fact n.Prime] {Ty : Type} (E : Env n Ty) (A : IArith) (rip : Bytes → Bytes)
    (hnumb : NumberBytes E) (hA : IntContract E A) (hD : DigestLengthContract E rip)
    (hkey : KeyLengthContract E) (w : List Bytes) (hacc : TagBytesAccept E A rip script w) :
    ∃ (v : TLabel → Bytes) (last : Bytes) (S : TW) (rs : List PRead) (sepEnd : ℕ),
      w = (below0 lock.ngroups lock.gates.length).reverse.map v ++ [last] ∧
      twalkRun (fun p => E.hash160 (v (.gH p))) (fun g => rip (v (.tag g))) lock.G0
        ⟨lock.pool.reverse, fun _ => 0, [], []⟩ lock.evs = some S ∧
      twalkJoins S = true ∧
      flat rs = (belowEnd lock.gates.length).reverse.map v ∧
      PGatesRun E lock.gatesOff 0 lock.gates rs sepEnd ∧ CheckSig E sepEnd last lock.fresh ∧
      ((chainPlaces 0 rs).map fun p => script.drop p).Pairwise (· ≠ ·) ∧
      (∀ (i : ℕ) (r : PRead), rs[i]? = some r →
        (chainPlaces 0 rs)[i]? = some r.posX ∧ (chainPlaces 0 rs)[i + 1]? = some r.posY) :=
  tag_bytes_chain E A rip hnumb hA hD hkey lock script parse_eq ok len20 nodup chain w hacc

end TagFirstLevel95

end Gate
