/-
TagFirstNear87: the candidate with tags over groups, checked first, interleaved, given as its bytes. Written by
`gate-proof/check/tagfirst_instance.py` from the builder; do not edit by hand.

The row near87 of `research/tagfirst/levels/near.json` on the branch `tagfirst-levels` of
veilgets/test-pqsb-stuff (the lock nearest the shipped level 87), with the published spend leaving at most 2 arrangements.
Built by `ilock.script_of` through `irun.ILock` (research/tagfirst/ilock.py of commit 33dbd7b with this repository's qsb2, the files of tagfirst-import (5de2bce), read from pqai-btc-everything/implementation-app) from the public test label 'tagfirst check'.
Its secrets follow from that label: a test lock, never to be funded.

2,686 bytes, schedule `AlBllCllllf` with joins `224`, 8 positions that ask [55, 59, 59, 59, 59, 59, 59, 59] bytes,
113 commitments, 3 groups. The events are those of `ilock.events`.

`bytes_eq` and `parse_eq` are checked by Lean's kernel, which runs the model's script and the parser of
`TagFirstBytes.lean` on these bytes (`decide +kernel`, no axiom). `ok` is what `tlock_sound` asks of the schedule,
also by the kernel. `sound` is `tag_bytes_chain` for them.
-/
import GateProof.TagFirstCases

namespace Gate

namespace TagFirstNear87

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
    h "a331ade0b307d32f12a04e7248516e602174866e",
    h "83302a156cd71999b0e8b3eded3c875dbcff969a",
    h "d6e0e28706abfa35f575053d9183907e4a403bb5",
    h "8668bfc311e9ebec2fc517ff178ceba82d2d9a9f",
    h "7f6908daa67e630261ab0e3e73fc6e48b4657c1c",
    h "eb16852353bc21032d3bd89712b8661c128bdb95",
    h "0640f069108a42784caeed0ce918697bdb59d3c3",
    h "f740de7b0763fad051a09755bbf03003a94c32bf",
    h "2931a8930552f3ca119b713bcbddb892f8b5b60c",
    h "02def4a28561eca6dfd7aa36839b1181c315c862",
    h "606711d531cdb1cbded3f028f00439645d1c6531",
    h "ddbc4ab3567da195b4ef0594ab93b77d731cb538",
    h "d0143f3e4e180166b91c47c863e3dcad7febe9f8",
    h "65f5b2ec079b4b47e56782930f2e1343a58e4bb0",
    h "06cb5a7f25cdc0d9dafba4938f1229de90b3c737",
    h "3b9c52c799907af1e133036f2a95901ac79b8e59",
    h "b80101bc47af9a4c06383fd1c642d978686a016f",
    h "62c55eb31fb83c87db8484aacb39bfbf02a0370b",
    h "b23dc8a38b6e61aa5d76a7f49eece7d9e1d62a81",
    h "f6daf93470b8897ac0499bd8887e82192d43dcc8",
    h "f76c336adb30dd44adaa4fb4c434b081be192169",
    h "f190da25c44659cfa101b1144a04b5d2723092d6",
    h "85835cee0dcbd73e64775c6d8747f6924dac055a",
    h "e1754e9a7471f76ec39703767875d6d7ba8c7f3c",
    h "5a1425094e5f2e7bdd0ad25cfca0ea4bce4986b5",
    h "7bf166228114df33c95e1800d5e7d37eb00c4231",
    h "635bffd9de9261a0011467c50c59f61ecbeac21a",
    h "e69f9a044fea2d6aad2984e41f7353f0d8b7cb93",
    h "000494001a8aeb0c308405c487056443558ffb57",
    h "1e595b7bd90a89fd3c2e0b6f9e47279829d7ab54",
    h "8b5e83b315532cf59be738a5a99921ff333befcf",
    h "6121dbf46b138cffec99d2ac4a1e0896b67b7099",
    h "b60c3079da12d140960fd2272141c6f7521a2505",
    h "73a34ebb9f07b0d1103cb1e8606995fc91c18f1d",
    h "ea74ce4e951d8b48f41a4ef5452c714a695e8d32",
    h "be5c8aa5007424a7461df02229e87a20cbbb99ea",
    h "eee37589a31134373dae1c50a764e22f03bec1d2",
    h "c7734e87a2081d2ba9f8f682a000911c401e3615",
    h "a25fd38febf8bdbf277de87cfd120b590d132146",
    h "e095ed72551702ee69623ccc3c880776fba28614",
    h "f102eaab6b907cff38af3d217bf06fee6daa789e",
    h "080fb043c2b3a81c00a8939df9c6b2c874b0d72e",
    h "6a96025e87c1ee589250a929154462cf6d6fb87f",
    h "97b6c2853d0b8631eb15ec989590cf7c4f94667e",
    h "b60e516ac077b9f1ad04d800839c1ab096bec06a",
    h "d47f069f8c5f8a642c2947e0f3bc6bca894c98e5",
    h "6a3b82444840536c8d5d57297ab2b0669f076cd1",
    h "2f94faf25c4209a201363acab9a843eeefa534db",
    h "fca71377badc15d2c03c8446de3f3307c3c65cc0",
    h "9b74ac9c93bacaea4368f93dcce5c332b148fd97",
    h "b7ed99420a14554203d7e1ee49da8bb62425aab9",
    h "bac9736e4c8d250c923e6dbddfc835804c7ba336",
    h "2f6e29c3e224a2bef27d9043d5364a6968cac398",
    h "c9a4215a863b1471740697b976a7577c4449d528",
    h "924cdfd952f3850ec39e3d6ccba2789ba07a006a",
    h "9649221c2f5422ea4d532aa30fc61da0f01948a4",
    h "5851f358c50ccfa482af6018996f575bf5eda1a9",
    h "89ae95900cb2c2c9df283c9447566e0f8fc75f25",
    h "3f077083168c20981f669d20610a10737063f9f4",
    h "8730bd99b3c96b900236f788185665ff9bd679f3",
    h "c89e963d478311b751cdcb2e1f6bd63e9bf664b7",
    h "2d293f0e7f6f07a52bcae1cd5adcb4d047c63ecc",
    h "ed7dbd9d8471412d16b3ea65471cd0a9f0616a64",
    h "7f871d120658b86472c53c9eedff25ec4d7e92c2",
    h "195811bea0aa7f67b725e0b37ac3a517703eaf13",
    h "b8fef13823430163cf1e50be0878d2fb9a3eda49",
    h "9e6b59a736eb2188d96781076e39563016701f29",
    h "681909612b2437faea6a81451439ad8d2d5812b2",
    h "1a60c2741795ca71a21446d634d5a51b8b611e47",
    h "e6df6c26c71564c9da6523213e6bf9ecc0b3ead5",
    h "f4979d73c09605437ac8f26b8d5a50bcfcb9c411",
    h "77440d4b60c715d5ddae04e8a6b4de18305a0844",
    h "4aba1e8b0d57ac0a6f465678f66d0c4f59bc1dcf",
    h "216a6200692db716b129daab194afeb9570d1100",
    h "4a18729ff41a81ce78b2713395fba4d0719e0e41",
    h "c62d0fd4c930bf48c834af9c9fc382b63d27dbae",
    h "cad51727a39d2107a963bb5b130a389ea5648cb1",
    h "13af4cc13656fb99bc0892c7875afbc1243e0a56",
    h "123aba17c11d2cdc661c1eeb925572dc602b9814",
    h "7f34025b8b4fa921f31d4c5a4fe89a4ce7d9b9b0",
    h "d89302f3f39433fa279f9ab37a4b7229b4fd9eeb",
    h "9c680dd123a072541d32af9608c097a68afab88c",
    h "32666f270c7999037e38e6fc1cad684a4756bafb",
    h "fc8017facedb3a89319158f8e55746bef2e9ad2a",
    h "391d5d06feb441ed76924f4f14747907416a7aaa",
    h "fa9c354f17947062c0ef43eac7890363d4fa7207",
    h "62b565359136b062657e4c2207343f806f05f55c",
    h "298742d3163f7590a32d7c09c5bed8c624feae85",
    h "d0d92c26c4acef892bf90f3c96205eed540076d3",
    h "c98959c6c5df1d4db95eca5a0f3aeab9b57593f2",
    h "a1cbc6671a9bc6b73fb2d0c1c06515fceb21faa5",
    h "ead01fab2d51ff5cec8660fcac7b115b9c7106f7",
    h "1f44ac763d630196e5bf48cc62aa0859c617091a",
    h "564dfc89455124662af00c6b013c04c3f414ee3d",
    h "a0fb9d359696d41aba829f8bb1ce82ee28fce8d8",
    h "9ea453ae9bcccf8014ee776c0ac1fd8caba60e5d",
    h "97c292ba268371ac8eb02922480663cbc0b8aa9d",
    h "da9d6af9a25036501110a5257f2db23547470bc6",
    h "077c3e6fe2f4f77a233c98221c2c4a9fea56b0e6",
    h "3473b1225c199aed07abf518d10da6c063fa5c7a",
    h "f27ce6843e5e4f369d89f25efad7d949996bc0ff",
    h "92a44a86ab016bee0e9dd3442e5b0bd6af726537",
    h "d3afa153abe3413697d5da43b0d41c27878b5c3f",
    h "caa9b1f0b07325f62c2fd0915e5ca9860d488150",
    h "04858309f130ed43a65c40ec24979594938adca7",
    h "f7d3e7c01c2aa0e53aa9d4c134a623126f835bd7",
    h "47bacd8ff7c258d61f44925f60fc3937f975ea79",
    h "0996a7ca8538f9162697b21aa17c077cc5bd7481",
    h "90485e3923a868715dcbf20996323de983b60579",
    h "343e7ff0589deccaa53fa8737910250f7d8adba2",
    h "7ce1a03d8b01729e3d818745a0ae2cbedca9800f",
    h "63b91c3d9a20416d03411e53a8a5299eaa2d59ce",
    h "8ef2d4c37ca01484dd181df89051855aa21d6c63"]
  ngroups := 3
  evs := [.grp 0 2 [6, 0], .look 0 1 0, .grp 1 2 [2, 1], .look 1 1 1, .look 1 0 2, .grp 2 4 [5, 4, 3], .look 2 2 3, .look 2 1 4, .look 2 0 5, .look 0 0 6, .free 7]
  gates := [⟨false, 55⟩, ⟨false, 59⟩, ⟨false, 59⟩, ⟨false, 59⟩, ⟨false, 59⟩, ⟨false, 59⟩, ⟨false, 59⟩, ⟨false, 59⟩]
  fresh := h "0395f8fcc3ead94f1b0ee0e990556f852c13423708308e763ce9f19fcb2c99e869"

/-- The bytes of the script, as `ilock.script_of` builds them. -/
def script : Bytes := h "14a331ade0b307d32f12a04e7248516e602174866e1483302a156cd71999b0e8b3eded3c875dbcff969a14d6e0e28706abfa35f575053d9183907e4a403bb5148668bfc311e9ebec2fc517ff178ceba82d2d9a9f147f6908daa67e630261ab0e3e73fc6e48b4657c1c14eb16852353bc21032d3bd89712b8661c128bdb95140640f069108a42784caeed0ce918697bdb59d3c314f740de7b0763fad051a09755bbf03003a94c32bf142931a8930552f3ca119b713bcbddb892f8b5b60c1402def4a28561eca6dfd7aa36839b1181c315c86214606711d531cdb1cbded3f028f00439645d1c653114ddbc4ab3567da195b4ef0594ab93b77d731cb53814d0143f3e4e180166b91c47c863e3dcad7febe9f81465f5b2ec079b4b47e56782930f2e1343a58e4bb01406cb5a7f25cdc0d9dafba4938f1229de90b3c737143b9c52c799907af1e133036f2a95901ac79b8e5914b80101bc47af9a4c06383fd1c642d978686a016f1462c55eb31fb83c87db8484aacb39bfbf02a0370b14b23dc8a38b6e61aa5d76a7f49eece7d9e1d62a8114f6daf93470b8897ac0499bd8887e82192d43dcc814f76c336adb30dd44adaa4fb4c434b081be19216914f190da25c44659cfa101b1144a04b5d2723092d61485835cee0dcbd73e64775c6d8747f6924dac055a14e1754e9a7471f76ec39703767875d6d7ba8c7f3c145a1425094e5f2e7bdd0ad25cfca0ea4bce4986b5147bf166228114df33c95e1800d5e7d37eb00c423114635bffd9de9261a0011467c50c59f61ecbeac21a14e69f9a044fea2d6aad2984e41f7353f0d8b7cb9314000494001a8aeb0c308405c487056443558ffb57141e595b7bd90a89fd3c2e0b6f9e47279829d7ab54148b5e83b315532cf59be738a5a99921ff333befcf146121dbf46b138cffec99d2ac4a1e0896b67b709914b60c3079da12d140960fd2272141c6f7521a25051473a34ebb9f07b0d1103cb1e8606995fc91c18f1d14ea74ce4e951d8b48f41a4ef5452c714a695e8d3214be5c8aa5007424a7461df02229e87a20cbbb99ea14eee37589a31134373dae1c50a764e22f03bec1d214c7734e87a2081d2ba9f8f682a000911c401e361514a25fd38febf8bdbf277de87cfd120b590d13214614e095ed72551702ee69623ccc3c880776fba2861414f102eaab6b907cff38af3d217bf06fee6daa789e14080fb043c2b3a81c00a8939df9c6b2c874b0d72e146a96025e87c1ee589250a929154462cf6d6fb87f1497b6c2853d0b8631eb15ec989590cf7c4f94667e14b60e516ac077b9f1ad04d800839c1ab096bec06a14d47f069f8c5f8a642c2947e0f3bc6bca894c98e5146a3b82444840536c8d5d57297ab2b0669f076cd1142f94faf25c4209a201363acab9a843eeefa534db14fca71377badc15d2c03c8446de3f3307c3c65cc0149b74ac9c93bacaea4368f93dcce5c332b148fd9714b7ed99420a14554203d7e1ee49da8bb62425aab914bac9736e4c8d250c923e6dbddfc835804c7ba336142f6e29c3e224a2bef27d9043d5364a6968cac39814c9a4215a863b1471740697b976a7577c4449d52814924cdfd952f3850ec39e3d6ccba2789ba07a006a149649221c2f5422ea4d532aa30fc61da0f01948a4145851f358c50ccfa482af6018996f575bf5eda1a91489ae95900cb2c2c9df283c9447566e0f8fc75f25143f077083168c20981f669d20610a10737063f9f4148730bd99b3c96b900236f788185665ff9bd679f314c89e963d478311b751cdcb2e1f6bd63e9bf664b7142d293f0e7f6f07a52bcae1cd5adcb4d047c63ecc14ed7dbd9d8471412d16b3ea65471cd0a9f0616a64147f871d120658b86472c53c9eedff25ec4d7e92c214195811bea0aa7f67b725e0b37ac3a517703eaf1314b8fef13823430163cf1e50be0878d2fb9a3eda49149e6b59a736eb2188d96781076e39563016701f2914681909612b2437faea6a81451439ad8d2d5812b2141a60c2741795ca71a21446d634d5a51b8b611e4714e6df6c26c71564c9da6523213e6bf9ecc0b3ead514f4979d73c09605437ac8f26b8d5a50bcfcb9c4111477440d4b60c715d5ddae04e8a6b4de18305a0844144aba1e8b0d57ac0a6f465678f66d0c4f59bc1dcf14216a6200692db716b129daab194afeb9570d1100144a18729ff41a81ce78b2713395fba4d0719e0e4114c62d0fd4c930bf48c834af9c9fc382b63d27dbae14cad51727a39d2107a963bb5b130a389ea5648cb11413af4cc13656fb99bc0892c7875afbc1243e0a5614123aba17c11d2cdc661c1eeb925572dc602b9814147f34025b8b4fa921f31d4c5a4fe89a4ce7d9b9b014d89302f3f39433fa279f9ab37a4b7229b4fd9eeb149c680dd123a072541d32af9608c097a68afab88c1432666f270c7999037e38e6fc1cad684a4756bafb14fc8017facedb3a89319158f8e55746bef2e9ad2a14391d5d06feb441ed76924f4f14747907416a7aaa14fa9c354f17947062c0ef43eac7890363d4fa72071462b565359136b062657e4c2207343f806f05f55c14298742d3163f7590a32d7c09c5bed8c624feae8514d0d92c26c4acef892bf90f3c96205eed540076d314c98959c6c5df1d4db95eca5a0f3aeab9b57593f214a1cbc6671a9bc6b73fb2d0c1c06515fceb21faa514ead01fab2d51ff5cec8660fcac7b115b9c7106f7141f44ac763d630196e5bf48cc62aa0859c617091a14564dfc89455124662af00c6b013c04c3f414ee3d14a0fb9d359696d41aba829f8bb1ce82ee28fce8d8149ea453ae9bcccf8014ee776c0ac1fd8caba60e5d1497c292ba268371ac8eb02922480663cbc0b8aa9d14da9d6af9a25036501110a5257f2db23547470bc614077c3e6fe2f4f77a233c98221c2c4a9fea56b0e6143473b1225c199aed07abf518d10da6c063fa5c7a14f27ce6843e5e4f369d89f25efad7d949996bc0ff1492a44a86ab016bee0e9dd3442e5b0bd6af72653714d3afa153abe3413697d5da43b0d41c27878b5c3f14caa9b1f0b07325f62c2fd0915e5ca9860d4881501404858309f130ed43a65c40ec24979594938adca714f7d3e7c01c2aa0e53aa9d4c134a623126f835bd71447bacd8ff7c258d61f44925f60fc3937f975ea79140996a7ca8538f9162697b21aa17c077cc5bd74811490485e3923a868715dcbf20996323de983b6057914343e7ff0589deccaa53fa8737910250f7d8adba2147ce1a03d8b01729e3d818745a0ae2cbedca9800f1463b91c3d9a20416d03411e53a8a5299eaa2d59ce148ef2d4c37ca01484dd181df89051855aa21d6c63028f007a01727a6e94907a029b007aa6887a017279a98801797a01757a6e94907a0297007aa6887a017579a9887a017779a9880283007a017f7a017b7a6f94947a0291007aa6887a017b79a9887a017d79a9887a017f79a9887a02810079a9880283007a7a02840079a9886d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d785379ad53798201378878adabadad785379ad537982013b8878adabadad785379ad537982013b8878adabadad785379ad537982013b8878adabadad785379ad537982013b8878adabadad785379ad537982013b8878adabadad785379ad537982013b8878adabadad785379ad537982013b8878adabadad210395f8fcc3ead94f1b0ee0e990556f852c13423708308e763ce9f19fcb2c99e869ac"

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

end TagFirstNear87

end Gate
