/-
TagFirstLevel100: the candidate with tags over groups, checked first, interleaved, given as its bytes. Written by
`gate-proof/check/tagfirst_instance.py` from the builder; do not edit by hand.

The row of target 100 of `research/tagfirst/levels/levels.json` on the branch `tagfirst-levels` of
veilgets/test-pqsb-stuff, with the published spend leaving at most 6 arrangements.
Built by `ilock.script_of` through `irun.ILock` (research/tagfirst/ilock.py of commit 33dbd7b with this repository's qsb2, the files of tagfirst-import (5de2bce), read from pqai-btc-everything/implementation-app) from the public test label 'tagfirst check'.
Its secrets follow from that label: a test lock, never to be funded.

2,036 bytes, schedule `AllBlClllllf` with joins `424`, 9 positions that ask [54, 59, 59, 59, 59, 59, 59, 59, 59] bytes,
82 commitments, 3 groups. The events are those of `ilock.events`.

`bytes_eq` and `parse_eq` are checked by Lean's kernel, which runs the model's script and the parser of
`TagFirstBytes.lean` on these bytes (`decide +kernel`, no axiom). `ok` is what `tlock_sound` asks of the schedule,
also by the kernel. `sound` is `tag_bytes_chain` for them.
-/
import GateProof.TagFirstCases

namespace Gate

namespace TagFirstLevel100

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
    h "c52fb2051145c3d2e3206f4a4168f107b22eb383",
    h "a0456d93976664a2c86cfb9c53efd3b2b3fe5150",
    h "8d80782538b549c77abffb326a13e7bb2ac992f4",
    h "e85ee24fcf05076f52af3ef39a62263d27195903",
    h "9535de406e35ef28de12365b99157fc7d7c92182",
    h "7c2b20c2abaf08c6da4ae20e46f04569a73044e2",
    h "1a3db2e3d1455ca4fa7f8b445544d727964dbca0",
    h "471aa88465b8a888ca62ba7c81466139a4d1dea3",
    h "274ba07629dd3653fde2fe2738fd951b43fcca8b",
    h "98b5e08b9d4558e8064cb802335aa4a0ae5b139a",
    h "1b1c425a0a73a3e07593c748f6d3261e1509a691",
    h "ebd174b47ff65d5109045ebc74cc58e9b269a2dc",
    h "06642ad468b78dbbf6a32f521b33b161aeb5d55f",
    h "ed0aeb7630bb23ecf05bf2bbc502ee80cd46e8a1",
    h "c466598d7fee3d391a87facaf447b9a8cfb7c123",
    h "3683495adc14ec0a7ec43a0f3a339548edac65f8",
    h "b629346d9e606ee27d3bedd35332258d77f59046",
    h "230a8a90140813c6cdd2bf043af5837200aae126",
    h "bffd3563966e4598aa4c297d6912e941b3368751",
    h "020d1c558cab405720b7bf28a489142003efa4fa",
    h "ea7310017d01736254db5a890f0f345428737302",
    h "15e6ff62d3127c75dd29a69ecb3851b816c1b271",
    h "bc7b4d15fa2b6a0d52a4e36de1fb68a6c6e0ad09",
    h "a32342c2156996fd2b02b8855036b50954b35593",
    h "1bd3db8d6c02546422903e4cda77fac266044760",
    h "6d326543a8c22cc526b68f22958269df8ebaae2d",
    h "2f0f5bb9e56dfb8d3f621d23ab24021fd09a2f5b",
    h "62102f16b16dd1cbd17870e1b2abfe647084a2f8",
    h "0ac1ab556dd52b4a86aa8526e98463049633eef3",
    h "45b3fdc34312ffa2c2670e583e4ddde6a674bc97",
    h "91524288b230c69aad2821951fcdc24cae20ec1b",
    h "b7e4038036628f1b2fb012afe84fcee5e919038b",
    h "9cb2a60df87547f78b71650eed91255dd656c42a",
    h "1665872230671959ca2a37f634b58368f762850a",
    h "7bf1b8203d88a9f0b8b5ae12d81679c399426a67",
    h "7d7501437b832c5201ce8b737655d48461ffc1d2",
    h "441e0308f80958a7d3fd2bb8a83688d2fc4698be",
    h "baf316965ede456f06fabd4561714e9d769506a1",
    h "1c9936ee1080a24bb93613498c0b7780aea5fbb2",
    h "13557d277b459e408fdbbee49a51d64f67d169a0",
    h "7c7ac38756e81040126b93c8c58b5f2b447ab179",
    h "57b8300eb917cecdbb8d1d846af25896c52ae929",
    h "db82472faafe2eafa07635a592fff34a30982a44",
    h "e5aae288f8f456c03021822a9417fe41fef5aca3",
    h "6759dc1fa7d086c9b61ef4088512033ac313d4b3",
    h "e62fb94d6d73794e6345a64933766919eb514ac4",
    h "882427f3646ac65782104c58c541f7c4ab02347a",
    h "70b3aa51c20104b92e1ebda6bdfcf091f50fce57",
    h "61eedfb3db6365e2e94ef3e2deafec862fe96088",
    h "30cc72759b01728b773205bbcab4f09384346ded",
    h "ac4da5fa8676a7555a402eff143f19a32bad18c1",
    h "8b863193590737dc9899f20474394c0bfcf2d085",
    h "7417fdbc694affa7b6833023f01a0a06035b80b8",
    h "c8cc892068c688a6a15748af0d1e038e44661b5f",
    h "4ca785b71644b74cdee19b0621d10e4cd8a0b27a",
    h "3b2b236227bfa78b45a1229d682c74c5522bd8a8",
    h "1eef6919bcf0ee302a1363ede7e1b035a47f8da2",
    h "0ad11e75d6b34b3b9cf92ce8ed8a4648581c79c3",
    h "c79d097dddae02e80953c9d032f9161d0b04ec8a",
    h "ad25418231652b6acde306c229b891bb40e87aa0",
    h "011150c5af34286a04fa958279118b7c6add003e",
    h "34b1592bce457ba39b725801ac1547163fb59975",
    h "cccf3b0ea3aadf220951e95d9fc4025b98985380",
    h "886d7e047957b6259b3857228b07961322f1264b",
    h "f8e18a8f72f9d3b5e9f8cb8708dc7740d5dcba2c",
    h "54ed27b777e8227cc5b8b59674cf0a9389ad0baa",
    h "b685cd5986d29d8defec9c9702618ca528b4eb27",
    h "f791f0ab8ba4ae168eb281f347736e377adf1e1a",
    h "36cd91fbc046eef71489fa7e9c6333a6ab436f30",
    h "ef3f4d584dc8c52931592139d7cd2a743789e2d5",
    h "647ee729de3d29db4759494aa89bd028f40a5087",
    h "2a93fdacd29cbdad887b2937eff3a5efb4e9a479",
    h "e280f4089198b74f1b51c9a7b3ed4b42d325b843",
    h "11a838d92a5cf183b13be9c73b61197312f8a90d",
    h "bdf524b217cbf285552b35f5f1cb6e2de72daa94",
    h "3086f7374a838148458bb379419a48db105515e9",
    h "ec3562bc2b48028e986b2d82ac4955d381afd5c9",
    h "72eec69b09b0f2ea1ea6d54672f45a4fc252a5ec",
    h "912732aba40ca75c04511fe7e6c2887df327943d",
    h "1668bbf3786b71b42ae1b2fa89e12d47482e690b",
    h "66462368396eb2498dd6a4a6fd04fa1088106686",
    h "b49790713c25a04374fb7066b4c098fb7b58b544"]
  ngroups := 3
  evs := [.grp 0 4 [7, 1, 0], .look 0 2 0, .look 0 1 1, .grp 1 2 [6, 2], .look 1 1 2, .grp 2 4 [5, 4, 3], .look 2 2 3, .look 2 1 4, .look 2 0 5, .look 1 0 6, .look 0 0 7, .free 8]
  gates := [⟨false, 54⟩, ⟨false, 59⟩, ⟨false, 59⟩, ⟨false, 59⟩, ⟨false, 59⟩, ⟨false, 59⟩, ⟨false, 59⟩, ⟨false, 59⟩, ⟨false, 59⟩]
  fresh := h "02d60947f3e34f846391bb72964c0937d8933a4b90f8ecc1225b7c7c5e3fa16f6e"

/-- The bytes of the script, as `ilock.script_of` builds them. -/
def script : Bytes := h "14c52fb2051145c3d2e3206f4a4168f107b22eb38314a0456d93976664a2c86cfb9c53efd3b2b3fe5150148d80782538b549c77abffb326a13e7bb2ac992f414e85ee24fcf05076f52af3ef39a62263d27195903149535de406e35ef28de12365b99157fc7d7c92182147c2b20c2abaf08c6da4ae20e46f04569a73044e2141a3db2e3d1455ca4fa7f8b445544d727964dbca014471aa88465b8a888ca62ba7c81466139a4d1dea314274ba07629dd3653fde2fe2738fd951b43fcca8b1498b5e08b9d4558e8064cb802335aa4a0ae5b139a141b1c425a0a73a3e07593c748f6d3261e1509a69114ebd174b47ff65d5109045ebc74cc58e9b269a2dc1406642ad468b78dbbf6a32f521b33b161aeb5d55f14ed0aeb7630bb23ecf05bf2bbc502ee80cd46e8a114c466598d7fee3d391a87facaf447b9a8cfb7c123143683495adc14ec0a7ec43a0f3a339548edac65f814b629346d9e606ee27d3bedd35332258d77f5904614230a8a90140813c6cdd2bf043af5837200aae12614bffd3563966e4598aa4c297d6912e941b336875114020d1c558cab405720b7bf28a489142003efa4fa14ea7310017d01736254db5a890f0f3454287373021415e6ff62d3127c75dd29a69ecb3851b816c1b27114bc7b4d15fa2b6a0d52a4e36de1fb68a6c6e0ad0914a32342c2156996fd2b02b8855036b50954b35593141bd3db8d6c02546422903e4cda77fac266044760146d326543a8c22cc526b68f22958269df8ebaae2d142f0f5bb9e56dfb8d3f621d23ab24021fd09a2f5b1462102f16b16dd1cbd17870e1b2abfe647084a2f8140ac1ab556dd52b4a86aa8526e98463049633eef31445b3fdc34312ffa2c2670e583e4ddde6a674bc971491524288b230c69aad2821951fcdc24cae20ec1b14b7e4038036628f1b2fb012afe84fcee5e919038b149cb2a60df87547f78b71650eed91255dd656c42a141665872230671959ca2a37f634b58368f762850a147bf1b8203d88a9f0b8b5ae12d81679c399426a67147d7501437b832c5201ce8b737655d48461ffc1d214441e0308f80958a7d3fd2bb8a83688d2fc4698be14baf316965ede456f06fabd4561714e9d769506a1141c9936ee1080a24bb93613498c0b7780aea5fbb21413557d277b459e408fdbbee49a51d64f67d169a0147c7ac38756e81040126b93c8c58b5f2b447ab1791457b8300eb917cecdbb8d1d846af25896c52ae92914db82472faafe2eafa07635a592fff34a30982a4414e5aae288f8f456c03021822a9417fe41fef5aca3146759dc1fa7d086c9b61ef4088512033ac313d4b314e62fb94d6d73794e6345a64933766919eb514ac414882427f3646ac65782104c58c541f7c4ab02347a1470b3aa51c20104b92e1ebda6bdfcf091f50fce571461eedfb3db6365e2e94ef3e2deafec862fe960881430cc72759b01728b773205bbcab4f09384346ded14ac4da5fa8676a7555a402eff143f19a32bad18c1148b863193590737dc9899f20474394c0bfcf2d085147417fdbc694affa7b6833023f01a0a06035b80b814c8cc892068c688a6a15748af0d1e038e44661b5f144ca785b71644b74cdee19b0621d10e4cd8a0b27a143b2b236227bfa78b45a1229d682c74c5522bd8a8141eef6919bcf0ee302a1363ede7e1b035a47f8da2140ad11e75d6b34b3b9cf92ce8ed8a4648581c79c314c79d097dddae02e80953c9d032f9161d0b04ec8a14ad25418231652b6acde306c229b891bb40e87aa014011150c5af34286a04fa958279118b7c6add003e1434b1592bce457ba39b725801ac1547163fb5997514cccf3b0ea3aadf220951e95d9fc4025b9898538014886d7e047957b6259b3857228b07961322f1264b14f8e18a8f72f9d3b5e9f8cb8708dc7740d5dcba2c1454ed27b777e8227cc5b8b59674cf0a9389ad0baa14b685cd5986d29d8defec9c9702618ca528b4eb2714f791f0ab8ba4ae168eb281f347736e377adf1e1a1436cd91fbc046eef71489fa7e9c6333a6ab436f3014ef3f4d584dc8c52931592139d7cd2a743789e2d514647ee729de3d29db4759494aa89bd028f40a5087142a93fdacd29cbdad887b2937eff3a5efb4e9a47914e280f4089198b74f1b51c9a7b3ed4b42d325b8431411a838d92a5cf183b13be9c73b61197312f8a90d14bdf524b217cbf285552b35f5f1cb6e2de72daa94143086f7374a838148458bb379419a48db105515e914ec3562bc2b48028e986b2d82ac4955d381afd5c91472eec69b09b0f2ea1ea6d54672f45a4fc252a5ec14912732aba40ca75c04511fe7e6c2887df327943d141668bbf3786b71b42ae1b2fa89e12d47482e690b1466462368396eb2498dd6a4a6fd04fa108810668614b49790713c25a04374fb7066b4c098fb7b58b54401757a01587a01547a6f94947a0281007aa6887a015479a9887a015679a988016c7a01597a6e94907a017b7aa6887a015979a98801657a01617a015d7a6f94947a01777aa6887a015d79a9887a015f79a9887a016179a9887a016379a9887a016579a98801677a7a016879a9886d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d785379ad53798201368878adabadad785379ad537982013b8878adabadad785379ad537982013b8878adabadad785379ad537982013b8878adabadad785379ad537982013b8878adabadad785379ad537982013b8878adabadad785379ad537982013b8878adabadad785379ad537982013b8878adabadad785379ad537982013b8878adabadad2102d60947f3e34f846391bb72964c0937d8933a4b90f8ecc1225b7c7c5e3fa16f6eac"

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

end TagFirstLevel100

end Gate
