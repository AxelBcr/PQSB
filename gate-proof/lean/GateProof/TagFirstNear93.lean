/-
TagFirstNear93: the candidate with tags over groups, checked first, interleaved, given as its bytes. Written by
`gate-proof/check/tagfirst_instance.py` from the builder; do not edit by hand.

The row near93 of `research/tagfirst/levels/near.json` on the branch `tagfirst-levels` of
veilgets/test-pqsb-stuff (the lock nearest the shipped level 93), with the published spend leaving at most 4 arrangements.
Built by `ilock.script_of` through `irun.ILock` (research/tagfirst/ilock.py of commit 33dbd7b with this repository's qsb2, the files of tagfirst-import (5de2bce), read from pqai-btc-everything/implementation-app) from the public test label 'tagfirst check'.
Its secrets follow from that label: a test lock, never to be funded.

2,036 bytes, schedule `AllBlClllllf` with joins `424`, 9 positions that ask [55, 59, 59, 59, 59, 59, 59, 59, 59] bytes,
82 commitments, 3 groups. The events are those of `ilock.events`.

`bytes_eq` and `parse_eq` are checked by Lean's kernel, which runs the model's script and the parser of
`TagFirstBytes.lean` on these bytes (`decide +kernel`, no axiom). `ok` is what `tlock_sound` asks of the schedule,
also by the kernel. `sound` is `tag_bytes_chain` for them.
-/
import GateProof.TagFirstCases

namespace Gate

namespace TagFirstNear93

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
    h "a59b743a5311e64560299c42ee6f35269e5a5e42",
    h "66bcce84a984fe0cb17c3dcff5783abdcde90795",
    h "717ed2fb6f988156805f43210044a63a14987e5c",
    h "95525b1500c5216f4393198757773a89ee493055",
    h "bcc6465e97b9cae6eef0ac2ec8529b638a15aaae",
    h "99132d2ca98dd9b6bb34c3ba5927365809f35201",
    h "f2a5a644e813e958cfc488ff031fa8cd9bae25ce",
    h "986e46f47b6105be7743343dfecddb67ccf2bf06",
    h "c1afd913d5d0d28f66a6972d041f5ffbc2f83ee3",
    h "3b7c21df2150f5b324e3ad960400b50893c6b2e3",
    h "7098738877fe684736c793b241b20dc8992ae2cd",
    h "a2f858e84de2a68b8679279a779f562028f454d1",
    h "53cd7a96dea5af75368dd547c9d15dee59397a10",
    h "c78ecc9ac40f349cbd2daf196e0a70925f11669b",
    h "e8057a1f576cbebe32a56c8026d9816fd641343e",
    h "e99ef73ad10dcc83d94d49efa0a3efa477bc9265",
    h "39d98d64248a1d73b48cb0c95ed3a7c3ad359760",
    h "7c127724bb44a3fa3db74eae97db220eef53d671",
    h "f5ec598430613fe26fc8af5f44c47469d8f2a9f3",
    h "baa9bf86fad26b62744649ac0c880532b4bd1cb6",
    h "ee34c73e9bad1240d15fa7338a6247bf0a9a1541",
    h "1fe8942c8a441ba83b15b6b3597e6813f95dccf2",
    h "e5c5413201eb4503d5a9cc2ec8356be2c0771309",
    h "7b82b0e9dcef8d9dede4d0584f264ae7ebe0503e",
    h "b2cd6a6cf8e155680780247e206f66d9c4dd6720",
    h "adbf1543c6ab91bca47c06580e84f4f6cda4e3ec",
    h "004effda7f276149cda9b1daa54eb6831320405e",
    h "5d9d128b02371d8651ca6ae0a3cdf27f9d503c2c",
    h "0b5f7d7633713f5479bc1ba7d176ea8daa2b57d4",
    h "ba13a47ba7caf20c39ba88635b6778e313c23979",
    h "10fd239d4028a612c6e343beb27380a887de3c51",
    h "a9399f9737c65c208e91eafdd86d224d9c84991c",
    h "3ee285d4dd4a213abe6f8e20cd3b32933653df3b",
    h "48a7b5c0c6a51242f8d77c01c9be44914a5ab584",
    h "a039c09b887fddf262e3ff077ce43c9684d60a83",
    h "c9ae72cfe21a6ede62195650a8b60dd6bb01d794",
    h "561ec27e19c866a3478d5b4600801ece166c816a",
    h "70ef7cf338008a5fac9512f35a893690e0ded95b",
    h "ea02a108db7242c0a79eb33ed1784fc4ce55e971",
    h "753d793611a9854d644033c90358ecd0ccecb217",
    h "6b9c2e7f64123a4a158862176f4d00c14b220e52",
    h "0533d142f06ff4fa0434f29e7cbe4987aa99ff6f",
    h "366a2ac501067ab76073831c85ba227dfa403f8e",
    h "0b81cc18d4eecea197dc8670dd123b455991cbba",
    h "eb5a22b7467931adcc10b537dbc8babb0369b5bd",
    h "5d44e40c45ef072c5d506055ed6fb1f3087ebefe",
    h "5b27fbe908f1c048fb92799460f68098dce874ed",
    h "95b912e8abd104b78be654178c5a95c039a09e4f",
    h "337e6103c2d37d89b4bf5e7d08488d14695ef5b0",
    h "8e4d52519debc427319db4ab96db11ad846b488f",
    h "3260437f4ccfe07e6d226b2d14298b5b7464291b",
    h "d5eda6a81eb8232708506778354374a276797bb6",
    h "7c62dabbe9b75199c785a4095ba2d2c7fb9786e3",
    h "6b5f08ba55fc50ba29be821dcdfa2deec6958728",
    h "943ff5d8df500c2a39a541ae4abc36ca13f1d16f",
    h "7f3f51c89880d388e01fed057df921232168013d",
    h "3b8aa72c9202428941e68c1a7e95b8c907ca6635",
    h "14390bca9bce3f5748f27c46ff87950adf62a20e",
    h "fbd3fdb0ee3cab49c692ca94ee4658719fb00b74",
    h "b0ed678df8e04c8b86f48b242db4f21d6c50a944",
    h "7167055845894a7c7f3340619aadb9c4cb88e841",
    h "ffab9880933e09f5001dc8e8adffb914c1a8280b",
    h "22f4a5a88fb1fa6f752c0d7f84aeac49b0f29aaf",
    h "b5e8b3bb227d4738d43a3f12285f514610957d59",
    h "5b559a28202afa3fd85f58479defbab6b168e364",
    h "f677f147f0eb0c271a85abf94663df760f4194e3",
    h "30f85b04a764b3f3593cd3acc382d50f7cfb9085",
    h "e2d00d609b1551b31d3a15a0b2f507c91ab8df46",
    h "a108b5cdc95247d8b1feed9ade70fc5f7a7f73ae",
    h "98f6fbd942ae6cc743da6921b27511a4731bfa60",
    h "1d13c71272a8d8eb7e26ee6a4ba45781f7af5e46",
    h "117ce7096169212efcb50eb7998f62d8034b236b",
    h "b0623769bc1e5421f4d3eb6243915f849141f220",
    h "9b814e56e25950094ee7736be8d50e424c260675",
    h "e8209ac5f360414eb8e7a8b1661ec59b2df27475",
    h "977a4e0bca4a84c093da8a9269753813aecdc93f",
    h "aea85d84654a10cb5fc488110f9b23f9768b95cb",
    h "0a6c65d2ff0b2bc765a9ecb1e0179006489f97a3",
    h "1dd6b77f55d35ac5f9ff00a4e9304a455a953544",
    h "ae45dfd365d7e410d475fbf5e5f8c0c25569b411",
    h "41a537835c2b8e4da41f07f1dc521225cf8ae7b5",
    h "aea8a3d7082cb538f1a81f38323d9d649462d0a5"]
  ngroups := 3
  evs := [.grp 0 4 [7, 1, 0], .look 0 2 0, .look 0 1 1, .grp 1 2 [6, 2], .look 1 1 2, .grp 2 4 [5, 4, 3], .look 2 2 3, .look 2 1 4, .look 2 0 5, .look 1 0 6, .look 0 0 7, .free 8]
  gates := [⟨false, 55⟩, ⟨false, 59⟩, ⟨false, 59⟩, ⟨false, 59⟩, ⟨false, 59⟩, ⟨false, 59⟩, ⟨false, 59⟩, ⟨false, 59⟩, ⟨false, 59⟩]
  fresh := h "03da4be3ff211c861a100c8af5b709a93c3e1363417ae0a68b316c6f0d803ea0c5"

/-- The bytes of the script, as `ilock.script_of` builds them. -/
def script : Bytes := h "14a59b743a5311e64560299c42ee6f35269e5a5e421466bcce84a984fe0cb17c3dcff5783abdcde9079514717ed2fb6f988156805f43210044a63a14987e5c1495525b1500c5216f4393198757773a89ee49305514bcc6465e97b9cae6eef0ac2ec8529b638a15aaae1499132d2ca98dd9b6bb34c3ba5927365809f3520114f2a5a644e813e958cfc488ff031fa8cd9bae25ce14986e46f47b6105be7743343dfecddb67ccf2bf0614c1afd913d5d0d28f66a6972d041f5ffbc2f83ee3143b7c21df2150f5b324e3ad960400b50893c6b2e3147098738877fe684736c793b241b20dc8992ae2cd14a2f858e84de2a68b8679279a779f562028f454d11453cd7a96dea5af75368dd547c9d15dee59397a1014c78ecc9ac40f349cbd2daf196e0a70925f11669b14e8057a1f576cbebe32a56c8026d9816fd641343e14e99ef73ad10dcc83d94d49efa0a3efa477bc92651439d98d64248a1d73b48cb0c95ed3a7c3ad359760147c127724bb44a3fa3db74eae97db220eef53d67114f5ec598430613fe26fc8af5f44c47469d8f2a9f314baa9bf86fad26b62744649ac0c880532b4bd1cb614ee34c73e9bad1240d15fa7338a6247bf0a9a1541141fe8942c8a441ba83b15b6b3597e6813f95dccf214e5c5413201eb4503d5a9cc2ec8356be2c0771309147b82b0e9dcef8d9dede4d0584f264ae7ebe0503e14b2cd6a6cf8e155680780247e206f66d9c4dd672014adbf1543c6ab91bca47c06580e84f4f6cda4e3ec14004effda7f276149cda9b1daa54eb6831320405e145d9d128b02371d8651ca6ae0a3cdf27f9d503c2c140b5f7d7633713f5479bc1ba7d176ea8daa2b57d414ba13a47ba7caf20c39ba88635b6778e313c239791410fd239d4028a612c6e343beb27380a887de3c5114a9399f9737c65c208e91eafdd86d224d9c84991c143ee285d4dd4a213abe6f8e20cd3b32933653df3b1448a7b5c0c6a51242f8d77c01c9be44914a5ab58414a039c09b887fddf262e3ff077ce43c9684d60a8314c9ae72cfe21a6ede62195650a8b60dd6bb01d79414561ec27e19c866a3478d5b4600801ece166c816a1470ef7cf338008a5fac9512f35a893690e0ded95b14ea02a108db7242c0a79eb33ed1784fc4ce55e97114753d793611a9854d644033c90358ecd0ccecb217146b9c2e7f64123a4a158862176f4d00c14b220e52140533d142f06ff4fa0434f29e7cbe4987aa99ff6f14366a2ac501067ab76073831c85ba227dfa403f8e140b81cc18d4eecea197dc8670dd123b455991cbba14eb5a22b7467931adcc10b537dbc8babb0369b5bd145d44e40c45ef072c5d506055ed6fb1f3087ebefe145b27fbe908f1c048fb92799460f68098dce874ed1495b912e8abd104b78be654178c5a95c039a09e4f14337e6103c2d37d89b4bf5e7d08488d14695ef5b0148e4d52519debc427319db4ab96db11ad846b488f143260437f4ccfe07e6d226b2d14298b5b7464291b14d5eda6a81eb8232708506778354374a276797bb6147c62dabbe9b75199c785a4095ba2d2c7fb9786e3146b5f08ba55fc50ba29be821dcdfa2deec695872814943ff5d8df500c2a39a541ae4abc36ca13f1d16f147f3f51c89880d388e01fed057df921232168013d143b8aa72c9202428941e68c1a7e95b8c907ca66351414390bca9bce3f5748f27c46ff87950adf62a20e14fbd3fdb0ee3cab49c692ca94ee4658719fb00b7414b0ed678df8e04c8b86f48b242db4f21d6c50a944147167055845894a7c7f3340619aadb9c4cb88e84114ffab9880933e09f5001dc8e8adffb914c1a8280b1422f4a5a88fb1fa6f752c0d7f84aeac49b0f29aaf14b5e8b3bb227d4738d43a3f12285f514610957d59145b559a28202afa3fd85f58479defbab6b168e36414f677f147f0eb0c271a85abf94663df760f4194e31430f85b04a764b3f3593cd3acc382d50f7cfb908514e2d00d609b1551b31d3a15a0b2f507c91ab8df4614a108b5cdc95247d8b1feed9ade70fc5f7a7f73ae1498f6fbd942ae6cc743da6921b27511a4731bfa60141d13c71272a8d8eb7e26ee6a4ba45781f7af5e4614117ce7096169212efcb50eb7998f62d8034b236b14b0623769bc1e5421f4d3eb6243915f849141f220149b814e56e25950094ee7736be8d50e424c26067514e8209ac5f360414eb8e7a8b1661ec59b2df2747514977a4e0bca4a84c093da8a9269753813aecdc93f14aea85d84654a10cb5fc488110f9b23f9768b95cb140a6c65d2ff0b2bc765a9ecb1e0179006489f97a3141dd6b77f55d35ac5f9ff00a4e9304a455a95354414ae45dfd365d7e410d475fbf5e5f8c0c25569b4111441a537835c2b8e4da41f07f1dc521225cf8ae7b514aea8a3d7082cb538f1a81f38323d9d649462d0a501757a01587a01547a6f94947a0281007aa6887a015479a9887a015679a988016c7a01597a6e94907a017b7aa6887a015979a98801657a01617a015d7a6f94947a01777aa6887a015d79a9887a015f79a9887a016179a9887a016379a9887a016579a98801677a7a016879a9886d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d785379ad53798201378878adabadad785379ad537982013b8878adabadad785379ad537982013b8878adabadad785379ad537982013b8878adabadad785379ad537982013b8878adabadad785379ad537982013b8878adabadad785379ad537982013b8878adabadad785379ad537982013b8878adabadad785379ad537982013b8878adabadad2103da4be3ff211c861a100c8af5b709a93c3e1363417ae0a68b316c6f0d803ea0c5ac"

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

theorem shape : lock.gates.length = 9 ∧ lock.pool.length = 82 ∧ lock.ngroups = 3 ∧
    lock.evs.length = 12 := by
  decide +kernel

/-- **Every witness that these bytes accept,** for every environment under contract 3's companion and
contracts 5, 7 and 8, and every function `rip` for `OP_RIPEMD160`: the witness by name and one last
item; the walk of `ilock.run` takes every event, each position's opening and each group's tag giving
a different entry of the 82 commitments; every join holds; every gate's four checks hold and
`T` has exactly the gate's length; the last item verifies under the key; the 10 script codes are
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

end TagFirstNear93

end Gate
