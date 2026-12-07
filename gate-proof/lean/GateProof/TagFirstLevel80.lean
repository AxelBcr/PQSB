/-
TagFirstLevel80: the candidate with tags over groups, checked first, interleaved, given as its bytes. Written by
`gate-proof/check/tagfirst_instance.py` from the builder; do not edit by hand.

The row of target 80 of `research/tagfirst/levels/levels.json` on the branch `tagfirst-levels` of
veilgets/test-pqsb-stuff, with the published spend leaving at most 6 arrangements.
Built by `ilock.script_of` through `irun.ILock` (research/tagfirst/ilock.py of commit 33dbd7b with this repository's qsb2, the files of tagfirst-import (5de2bce), read from pqai-btc-everything/implementation-app) from the public test label 'tagfirst check'.
Its secrets follow from that label: a test lock, never to be funded.

2,036 bytes, schedule `AllBlClllllf` with joins `424`, 9 positions that ask [56, 59, 59, 59, 59, 59, 59, 59, 59] bytes,
82 commitments, 3 groups. The events are those of `ilock.events`.

`bytes_eq` and `parse_eq` are checked by Lean's kernel, which runs the model's script and the parser of
`TagFirstBytes.lean` on these bytes (`decide +kernel`, no axiom). `ok` is what `tlock_sound` asks of the schedule,
also by the kernel. `sound` is `tag_bytes_chain` for them.
-/
import GateProof.TagFirstCases

namespace Gate

namespace TagFirstLevel80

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
    h "05df9ed00e631cd8a5980defcd10146754111da6",
    h "89dd96d04ef9848ce4ee6b88d0d1f21749768f94",
    h "515ace674ad5dedb4223fe68c1472b1cd5450840",
    h "690b1405772aa55154cc7e2e4f7ba8823cff1f2c",
    h "0abce93bb76af3f8d6496ea02d398796eae6e2e0",
    h "675fb5c43fc88ce7fd547d58a7f36bb328c39bbd",
    h "fcdbdfa90a94c325380054d985750cdbcb8cb86d",
    h "40007ac49af5ac0a40c1105bcec691c5c90089de",
    h "ca6e51972b6c288d2269ba2d0d099bd19a4eb064",
    h "fd87be0402583e7d66e70f361462c3cda54dbb07",
    h "660caddace49b08c9a32ebb24fe9a6a2421fba3d",
    h "32e8dadeb501a944ff73da0f3a417048f18cf2cd",
    h "0929ec621a300af498864d049ef1b6eea3d88282",
    h "1dd758a3d1542c6c48044691230ca1fb90111582",
    h "5a1a905d73a89f9594f7d516ea6b051fe0b0b465",
    h "9b56cbb5a085273cb045ee4a5bee2a3a2f50e919",
    h "d9999c9fb4a0bf67ad1f1abe28f3df29bd5f1c87",
    h "0e18c743973ddb2bc64e68d3e1f075d046e3ab6f",
    h "6fe8f60965f7fa00d96cdee6f15cfafc0d3090a5",
    h "601b389d14658547c5188dd0896f2b3e70b4b4a2",
    h "b1092f58a09d51633eb7fcbcfc58a1ac7385162e",
    h "80bc54de61c1cf202ca6705dd39db7499d9462b4",
    h "244430db57d2e30a1af634d5e0d97d29ea47e697",
    h "bd29cc571f5fa7058786ce4d4906c37ca6b0dc5a",
    h "7bf5e7b9c2cf94b3e5de627e4733f3177728ee65",
    h "8d5ef00ca183d3f84670c27e843bf618e291d011",
    h "04aad1be0e0c86b6e608bb32e9c85173b1cf2234",
    h "16210e2e7240834cbba94fae045530cb5a40f205",
    h "5664627ba58815b21449a782f7b42a4b5f3ee511",
    h "3f0b56e13bb319b77c03a59a45a8aa170193c8a1",
    h "b30a2f049526d1ad00dde560337a335181bb254e",
    h "bd3412236d6718d239abf864091c125e951549e5",
    h "b9cfdde2a3257830a61185ec03c8537c11ae3cb4",
    h "b8908843e90f3540479ec7b305dcaf25953f2f1c",
    h "da58e0b3b098893b7ef49ac3d840053f6b98ab9f",
    h "61475e139258825ea2201309f94d04aa55de7bdf",
    h "7ac05ceb0191eca6fb6973534675c351a9c66ad0",
    h "d5af0f136abc34a76b50ef3a79731a8078bd4055",
    h "c90811fe89ee95a2a89c89b2dfabffef28c4f336",
    h "756ab03b906d49144d9bb2ea32db95bf0be70d93",
    h "e38384810b0c7a7090171daa69278ae59e1f844e",
    h "58b3c150902bb6cf35a84bcc36f682d34095070c",
    h "feecf9cbb5d67fd54472d79b1fd8ca806f74409e",
    h "f9e2f44e7db98dccd7c8850cc8847c9411bd95d6",
    h "6676776d9d3f0b26350ab430a47768b8eac65898",
    h "71d4e53d711d8b95837c4b5a51c419321142428d",
    h "2cc77e708e12defd1924c31f4aacf4e2d576ac27",
    h "338cac72a97dc0e9e685180201e34516b92bf42b",
    h "ec7684b4b63dc5435d4b539d99f8623073cf6a64",
    h "c04f5efca3a0d06e4b3caab80540b61d36ae351b",
    h "85b1e1c3ec70cae886947e3927d37e54a3b93e73",
    h "cedc91769b705caf32825ff61a550e7fa55982d2",
    h "04f9ea8b2e928efb755bca53a1b651bad5c50b55",
    h "a0cc328e9d561ddf143006728874def1273216c2",
    h "186fefe6ffe57396196511bcefd385588a3b498c",
    h "97f2d2d17a7e038fb074ac5012f9d4281963710a",
    h "a56431811a640e78fdaa9cd1bcfae33b534b9211",
    h "181ea41a57abbf8d0c28ddbb3cc43c2ace092d21",
    h "350f83080852553a5507e4fe89cdeae6683e5e10",
    h "f2f5a00917ae00e9521449c67dc10c66b18c9d93",
    h "0b9303d5d40952357529d696533d80bbf3792f4a",
    h "7f8337acec4a2ffa2ecc2d732df1c448a4a83e3b",
    h "34fa437a34fa29539d44d773ef1fff81c8d9df56",
    h "8ea7a6688e5348793b92e30d2a43bdcff6e4a0e3",
    h "36503dc564a07b48ae2af5414e31df1481cf8fc7",
    h "b18e4b679f4a52836edf6cb36720fc5203a65036",
    h "351e6086fc61557a3eef87756b75180f3d697e74",
    h "83ff2339f2021fe170d9ec5b027610cad8df0bd8",
    h "89971cfcc1da081352313f0b47a4fbb89faa2157",
    h "eed84eb938cc2e09fe097b0448d72fadab1888ad",
    h "4b0816e290667a9a873e5d348ce9eb5474d37807",
    h "6b4cb4ccb6f07e0bc3247175c603c0b5f39fa2df",
    h "a13fe414284b63167faecf796bd0de62e611707a",
    h "df647b702ade21ee7429170c08736027094ab6b7",
    h "c85773b0fadf340bcd43d415dcd5f45a56d5ae9b",
    h "1d0766f338948dcd32047b2a9dbfb179cb6dd732",
    h "abbe2cd064af39003f4ccf6a14cd49b84410ec00",
    h "64a3823acd979ef7f6fd1675d4912a2a09fdbdc9",
    h "8665c685eadb0728cc27dcf97ec482b280815ddb",
    h "556e9c960172596970decad93cd754ddd753ca80",
    h "bf336562920cade8eb62b49927b4d6be4b038bf4",
    h "3163c70681602ee4a87daf25cd7027c5fe01368e"]
  ngroups := 3
  evs := [.grp 0 4 [7, 1, 0], .look 0 2 0, .look 0 1 1, .grp 1 2 [6, 2], .look 1 1 2, .grp 2 4 [5, 4, 3], .look 2 2 3, .look 2 1 4, .look 2 0 5, .look 1 0 6, .look 0 0 7, .free 8]
  gates := [⟨false, 56⟩, ⟨false, 59⟩, ⟨false, 59⟩, ⟨false, 59⟩, ⟨false, 59⟩, ⟨false, 59⟩, ⟨false, 59⟩, ⟨false, 59⟩, ⟨false, 59⟩]
  fresh := h "03f582738bcc073aa65ff1d6ff30b1b003149f53357a9d113da02f39901dbfa4c6"

/-- The bytes of the script, as `ilock.script_of` builds them. -/
def script : Bytes := h "1405df9ed00e631cd8a5980defcd10146754111da61489dd96d04ef9848ce4ee6b88d0d1f21749768f9414515ace674ad5dedb4223fe68c1472b1cd545084014690b1405772aa55154cc7e2e4f7ba8823cff1f2c140abce93bb76af3f8d6496ea02d398796eae6e2e014675fb5c43fc88ce7fd547d58a7f36bb328c39bbd14fcdbdfa90a94c325380054d985750cdbcb8cb86d1440007ac49af5ac0a40c1105bcec691c5c90089de14ca6e51972b6c288d2269ba2d0d099bd19a4eb06414fd87be0402583e7d66e70f361462c3cda54dbb0714660caddace49b08c9a32ebb24fe9a6a2421fba3d1432e8dadeb501a944ff73da0f3a417048f18cf2cd140929ec621a300af498864d049ef1b6eea3d88282141dd758a3d1542c6c48044691230ca1fb90111582145a1a905d73a89f9594f7d516ea6b051fe0b0b465149b56cbb5a085273cb045ee4a5bee2a3a2f50e91914d9999c9fb4a0bf67ad1f1abe28f3df29bd5f1c87140e18c743973ddb2bc64e68d3e1f075d046e3ab6f146fe8f60965f7fa00d96cdee6f15cfafc0d3090a514601b389d14658547c5188dd0896f2b3e70b4b4a214b1092f58a09d51633eb7fcbcfc58a1ac7385162e1480bc54de61c1cf202ca6705dd39db7499d9462b414244430db57d2e30a1af634d5e0d97d29ea47e69714bd29cc571f5fa7058786ce4d4906c37ca6b0dc5a147bf5e7b9c2cf94b3e5de627e4733f3177728ee65148d5ef00ca183d3f84670c27e843bf618e291d0111404aad1be0e0c86b6e608bb32e9c85173b1cf22341416210e2e7240834cbba94fae045530cb5a40f205145664627ba58815b21449a782f7b42a4b5f3ee511143f0b56e13bb319b77c03a59a45a8aa170193c8a114b30a2f049526d1ad00dde560337a335181bb254e14bd3412236d6718d239abf864091c125e951549e514b9cfdde2a3257830a61185ec03c8537c11ae3cb414b8908843e90f3540479ec7b305dcaf25953f2f1c14da58e0b3b098893b7ef49ac3d840053f6b98ab9f1461475e139258825ea2201309f94d04aa55de7bdf147ac05ceb0191eca6fb6973534675c351a9c66ad014d5af0f136abc34a76b50ef3a79731a8078bd405514c90811fe89ee95a2a89c89b2dfabffef28c4f33614756ab03b906d49144d9bb2ea32db95bf0be70d9314e38384810b0c7a7090171daa69278ae59e1f844e1458b3c150902bb6cf35a84bcc36f682d34095070c14feecf9cbb5d67fd54472d79b1fd8ca806f74409e14f9e2f44e7db98dccd7c8850cc8847c9411bd95d6146676776d9d3f0b26350ab430a47768b8eac658981471d4e53d711d8b95837c4b5a51c419321142428d142cc77e708e12defd1924c31f4aacf4e2d576ac2714338cac72a97dc0e9e685180201e34516b92bf42b14ec7684b4b63dc5435d4b539d99f8623073cf6a6414c04f5efca3a0d06e4b3caab80540b61d36ae351b1485b1e1c3ec70cae886947e3927d37e54a3b93e7314cedc91769b705caf32825ff61a550e7fa55982d21404f9ea8b2e928efb755bca53a1b651bad5c50b5514a0cc328e9d561ddf143006728874def1273216c214186fefe6ffe57396196511bcefd385588a3b498c1497f2d2d17a7e038fb074ac5012f9d4281963710a14a56431811a640e78fdaa9cd1bcfae33b534b921114181ea41a57abbf8d0c28ddbb3cc43c2ace092d2114350f83080852553a5507e4fe89cdeae6683e5e1014f2f5a00917ae00e9521449c67dc10c66b18c9d93140b9303d5d40952357529d696533d80bbf3792f4a147f8337acec4a2ffa2ecc2d732df1c448a4a83e3b1434fa437a34fa29539d44d773ef1fff81c8d9df56148ea7a6688e5348793b92e30d2a43bdcff6e4a0e31436503dc564a07b48ae2af5414e31df1481cf8fc714b18e4b679f4a52836edf6cb36720fc5203a6503614351e6086fc61557a3eef87756b75180f3d697e741483ff2339f2021fe170d9ec5b027610cad8df0bd81489971cfcc1da081352313f0b47a4fbb89faa215714eed84eb938cc2e09fe097b0448d72fadab1888ad144b0816e290667a9a873e5d348ce9eb5474d37807146b4cb4ccb6f07e0bc3247175c603c0b5f39fa2df14a13fe414284b63167faecf796bd0de62e611707a14df647b702ade21ee7429170c08736027094ab6b714c85773b0fadf340bcd43d415dcd5f45a56d5ae9b141d0766f338948dcd32047b2a9dbfb179cb6dd73214abbe2cd064af39003f4ccf6a14cd49b84410ec001464a3823acd979ef7f6fd1675d4912a2a09fdbdc9148665c685eadb0728cc27dcf97ec482b280815ddb14556e9c960172596970decad93cd754ddd753ca8014bf336562920cade8eb62b49927b4d6be4b038bf4143163c70681602ee4a87daf25cd7027c5fe01368e01757a01587a01547a6f94947a0281007aa6887a015479a9887a015679a988016c7a01597a6e94907a017b7aa6887a015979a98801657a01617a015d7a6f94947a01777aa6887a015d79a9887a015f79a9887a016179a9887a016379a9887a016579a98801677a7a016879a9886d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d785379ad53798201388878adabadad785379ad537982013b8878adabadad785379ad537982013b8878adabadad785379ad537982013b8878adabadad785379ad537982013b8878adabadad785379ad537982013b8878adabadad785379ad537982013b8878adabadad785379ad537982013b8878adabadad785379ad537982013b8878adabadad2103f582738bcc073aa65ff1d6ff30b1b003149f53357a9d113da02f39901dbfa4c6ac"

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

end TagFirstLevel80

end Gate
