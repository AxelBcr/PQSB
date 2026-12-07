/-
TagLevel9: the candidate with tags over groups, checked first, interleaved, given as its bytes. Written by
`gate-proof/check/tagfirst_instance.py` from the builder; do not edit by hand.

The layout of 9 positions of `research/tagfirst/README.md`, branch `pqai-btc-tagfirst` at commit
33dbd7b, built by `ilock.script_of` through `irun.ILock` from the public test label 'tagfirst check'.
Its secrets follow from that label: a test lock, never to be funded.

2,036 bytes, schedule `AllBllClflll` with joins `324`, 9 positions that ask [55, 59, 59, 59, 59, 59, 59, 59, 59] bytes,
82 commitments, 3 groups. The events are those of `ilock.events`.

`bytes_eq` and `parse_eq` are checked by Lean's kernel, which runs the model's script and the parser of
`TagFirstBytes.lean` on these bytes (`decide +kernel`, no axiom). `ok` is what `tlock_sound` asks of the schedule,
also by the kernel. `sound` is `tag_bytes_chain` for them.
-/
import GateProof.TagFirstCases

namespace Gate

namespace TagLevel9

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
    h "69d0fbe1ca392282bf176e837691a5c27681948a",
    h "0e765fca5b25a6e53eb56125061e66199eb30256",
    h "0d65d3fe6d1127aac3b5b509f7ab7126fd22e89b",
    h "24312b0640fc5d1aad410e1d09a0f2308f75afd5",
    h "a7e6428cab526cf39e0d4df02d6f2efead50bfe1",
    h "9327978e0590aba289f754755a4538114482b364",
    h "50c6eb7d0651ef073d0be907f5ba6f368e1fe083",
    h "274921bb9959318013b301a30152aa20a70c2219",
    h "b62d556b08da06193f873775345a2a9f518bcc90",
    h "540b72a081a77a7db7192ea1763a53a8fb2dfa82",
    h "87bcd2206de7930195215a6699523f21c3d6f9e9",
    h "a49ea082e4fbc704a6f05aa1b1205a7931a1c0a3",
    h "c826b9110e3fcfd1176ffd991d2593b51f7c204a",
    h "40a9fac9e5d4aad902eb38755017af3adf1cab4c",
    h "f82e200a08ef79b92436661a82a6ab730e408e79",
    h "0f40d44b81cb5431b6e94706ca8438546349e324",
    h "db3eda3254725e35494f2216edb235e5e1c81588",
    h "1c2cd1e9f260ac51744c3673d7708523cb2556b8",
    h "be7b7c938eddeb2e9e7754bf6159337b144f01ae",
    h "53732d84c0a048f8ef4d27de584502528d3f80b5",
    h "99bc3222bddd6a62c9861fd4c8a8fa1d0365652c",
    h "f37adc5ce09988eb6ee59bd3031acbf3f2e65335",
    h "b5e25928366b58b1f01f2d937111e7caa9b69e74",
    h "a53177b9dc3cdc210badf16d542c3645f5bbb407",
    h "cc7d430a387ee551725307049ad38252fb4cc6b2",
    h "f9227dff5a93972d48a74601352befb5eeeafbf0",
    h "d6954f5bbfdbe635db4ad7a215dbde3239587234",
    h "9d2ccf47a2ef04999c67d37b819f032e7b1ee585",
    h "38c70a3183c7e212c9c59048afed27bef2fe20f4",
    h "1909f5439c2e09464267d8d2b3c9819243a47357",
    h "3fb63022c9ae7602bc7f6478332813b4b3359325",
    h "a1691cc9b9b697d586c0311cde75ad22bd3727ad",
    h "f345602d7c87fc1a4e239cfe18127651054a0198",
    h "15cd19ab12c00ec573993280a153eba28b8b92bb",
    h "f67682eacd9df06005832b859f99b260c1a3a467",
    h "30a009ff6375f99ef200165e80c6293155ea3b28",
    h "316d31dcab53708483490548edddc94c0512253a",
    h "46d14814eec2c254d718835193f40658b7136e64",
    h "c9e7e6c0d267be91b8300383833a4b6ba7e3d975",
    h "87c819187848ed8db4fa5f54359930a1db5c490b",
    h "f03e00a0225560f79fbf75d9d29f531aaab6661a",
    h "35b99d41e30d58f0829534fab1a65d8e45841f57",
    h "8ce980bf6bfbaa8d88b269463637079735a3163a",
    h "0fb5f90e8859cd338122f93d17cd8561c0d41ace",
    h "d0ad8b8a46454891d67cfe7fc3ddad1aa5bf2d4a",
    h "80b230e0ef047bd22fad0b7c18f79716d1d91715",
    h "a98ed0ef63aa14a2941c23412f2f4284c2fba83d",
    h "30260df684782ca1ab9c3673e074de7d0d515899",
    h "05a33918b1a2c160743f14393f96c7b2c23cf554",
    h "af84645b67d2c28fd4e49ef5fee6e3c390e44b7e",
    h "200581a86a9930a9c89582b064d8d0dd52d8cd94",
    h "68c7e96c4481e9050e78be3a3c1629037bd018df",
    h "f939ae23c8fb1693d042cbcda60a389605fa639b",
    h "57b3ffad61b1d5a2a0eea9b5eedcbac0a1e0a110",
    h "8d691b20402c9f804ad726360f42136f58d61fd7",
    h "7cd0cb2756593d89bd31e095aa92dcee9270fb1f",
    h "1b768e1e15179aa7f7b1868c760d9deec89d02cb",
    h "50b1125a9995b856067a4432d58dd14c2971e135",
    h "4ca7317d395ea6f2d8cf787c4e4ba8e6e9c4c395",
    h "761c3174460fb560a31f683aebf2f5e29a45afe9",
    h "86dd2fb867245e2ef9a833eb2b3de102acbbcd78",
    h "a650dea0f848b466490f9c1224a4eacd88835466",
    h "8b747db3f8083ebded6507f17d3f68646f9fc4d9",
    h "64b7ce45334318c07cdffaf5c99e58fc84503937",
    h "e1a317299581945552fd4635939be0695722f1ac",
    h "9b1f6228c3e64972e24436b0319c59a8e1aa36d6",
    h "397b9545d07f63d5a8de1d3535fcd5a7ff1d2b7b",
    h "a9865cfdaaa6d6b1809b9c95f363f2722978400d",
    h "42d98879e2563ab7c4e861169a8e743baa583f03",
    h "47ec657ff1854f677bdc84e07ce27542d2b42bbe",
    h "e23a8659c9b702ea85755d3aad479b2539552253",
    h "9009ed053c2acf1318ee63fd46c60e4e05bcae5c",
    h "4b7fb96d1074687e58bd906e62be83d212ad4d7c",
    h "39bddddb101b615a6304cf93ad91eb0747eb2b5b",
    h "bf2bfa6e2ab0ea7859379c1aa2bead8950a6948c",
    h "6552ae5d4d6f2b3724683ec3fc8468c4d70515ec",
    h "a37d96ae7a8f4e3749b24948dfa878fbf3387b82",
    h "67503152e1bb3818339659f5654551c5028f8ff2",
    h "25cd39a3db685f85ccdb38b6c9c9bdf2015b66fb",
    h "7bfd90139272d3ae5428fb46e4254126e4bedfc9",
    h "2ec6af39327279acbe7a72206d19a60723afaf81",
    h "f5b6962d8e5b69a4c977f67b8e8eba89fa542a0a"]
  ngroups := 3
  evs := [.grp 0 3 [8, 1, 0], .look 0 2 0, .look 0 1 1, .grp 1 2 [3, 2], .look 1 1 2, .look 1 0 3, .grp 2 4 [7, 6, 4], .look 2 2 4, .free 5, .look 2 1 6, .look 2 0 7, .look 0 0 8]
  gates := [⟨false, 55⟩, ⟨false, 59⟩, ⟨false, 59⟩, ⟨false, 59⟩, ⟨false, 59⟩, ⟨false, 59⟩, ⟨false, 59⟩, ⟨false, 59⟩, ⟨false, 59⟩]
  fresh := h "02e70513d2cdb4c058f7047c3ca4edbedb3c312254a908ae6e22803a0c643e9d56"

/-- The bytes of the script, as `ilock.script_of` builds them. -/
def script : Bytes := h "1469d0fbe1ca392282bf176e837691a5c27681948a140e765fca5b25a6e53eb56125061e66199eb30256140d65d3fe6d1127aac3b5b509f7ab7126fd22e89b1424312b0640fc5d1aad410e1d09a0f2308f75afd514a7e6428cab526cf39e0d4df02d6f2efead50bfe1149327978e0590aba289f754755a4538114482b3641450c6eb7d0651ef073d0be907f5ba6f368e1fe08314274921bb9959318013b301a30152aa20a70c221914b62d556b08da06193f873775345a2a9f518bcc9014540b72a081a77a7db7192ea1763a53a8fb2dfa821487bcd2206de7930195215a6699523f21c3d6f9e914a49ea082e4fbc704a6f05aa1b1205a7931a1c0a314c826b9110e3fcfd1176ffd991d2593b51f7c204a1440a9fac9e5d4aad902eb38755017af3adf1cab4c14f82e200a08ef79b92436661a82a6ab730e408e79140f40d44b81cb5431b6e94706ca8438546349e32414db3eda3254725e35494f2216edb235e5e1c81588141c2cd1e9f260ac51744c3673d7708523cb2556b814be7b7c938eddeb2e9e7754bf6159337b144f01ae1453732d84c0a048f8ef4d27de584502528d3f80b51499bc3222bddd6a62c9861fd4c8a8fa1d0365652c14f37adc5ce09988eb6ee59bd3031acbf3f2e6533514b5e25928366b58b1f01f2d937111e7caa9b69e7414a53177b9dc3cdc210badf16d542c3645f5bbb40714cc7d430a387ee551725307049ad38252fb4cc6b214f9227dff5a93972d48a74601352befb5eeeafbf014d6954f5bbfdbe635db4ad7a215dbde3239587234149d2ccf47a2ef04999c67d37b819f032e7b1ee5851438c70a3183c7e212c9c59048afed27bef2fe20f4141909f5439c2e09464267d8d2b3c9819243a47357143fb63022c9ae7602bc7f6478332813b4b335932514a1691cc9b9b697d586c0311cde75ad22bd3727ad14f345602d7c87fc1a4e239cfe18127651054a01981415cd19ab12c00ec573993280a153eba28b8b92bb14f67682eacd9df06005832b859f99b260c1a3a4671430a009ff6375f99ef200165e80c6293155ea3b2814316d31dcab53708483490548edddc94c0512253a1446d14814eec2c254d718835193f40658b7136e6414c9e7e6c0d267be91b8300383833a4b6ba7e3d9751487c819187848ed8db4fa5f54359930a1db5c490b14f03e00a0225560f79fbf75d9d29f531aaab6661a1435b99d41e30d58f0829534fab1a65d8e45841f57148ce980bf6bfbaa8d88b269463637079735a3163a140fb5f90e8859cd338122f93d17cd8561c0d41ace14d0ad8b8a46454891d67cfe7fc3ddad1aa5bf2d4a1480b230e0ef047bd22fad0b7c18f79716d1d9171514a98ed0ef63aa14a2941c23412f2f4284c2fba83d1430260df684782ca1ab9c3673e074de7d0d5158991405a33918b1a2c160743f14393f96c7b2c23cf55414af84645b67d2c28fd4e49ef5fee6e3c390e44b7e14200581a86a9930a9c89582b064d8d0dd52d8cd941468c7e96c4481e9050e78be3a3c1629037bd018df14f939ae23c8fb1693d042cbcda60a389605fa639b1457b3ffad61b1d5a2a0eea9b5eedcbac0a1e0a110148d691b20402c9f804ad726360f42136f58d61fd7147cd0cb2756593d89bd31e095aa92dcee9270fb1f141b768e1e15179aa7f7b1868c760d9deec89d02cb1450b1125a9995b856067a4432d58dd14c2971e135144ca7317d395ea6f2d8cf787c4e4ba8e6e9c4c39514761c3174460fb560a31f683aebf2f5e29a45afe91486dd2fb867245e2ef9a833eb2b3de102acbbcd7814a650dea0f848b466490f9c1224a4eacd88835466148b747db3f8083ebded6507f17d3f68646f9fc4d91464b7ce45334318c07cdffaf5c99e58fc8450393714e1a317299581945552fd4635939be0695722f1ac149b1f6228c3e64972e24436b0319c59a8e1aa36d614397b9545d07f63d5a8de1d3535fcd5a7ff1d2b7b14a9865cfdaaa6d6b1809b9c95f363f2722978400d1442d98879e2563ab7c4e861169a8e743baa583f031447ec657ff1854f677bdc84e07ce27542d2b42bbe14e23a8659c9b702ea85755d3aad479b2539552253149009ed053c2acf1318ee63fd46c60e4e05bcae5c144b7fb96d1074687e58bd906e62be83d212ad4d7c1439bddddb101b615a6304cf93ad91eb0747eb2b5b14bf2bfa6e2ab0ea7859379c1aa2bead8950a6948c146552ae5d4d6f2b3724683ec3fc8468c4d70515ec14a37d96ae7a8f4e3749b24948dfa878fbf3387b821467503152e1bb3818339659f5654551c5028f8ff21425cd39a3db685f85ccdb38b6c9c9bdf2015b66fb147bfd90139272d3ae5428fb46e4254126e4bedfc9142ec6af39327279acbe7a72206d19a60723afaf8114f5b6962d8e5b69a4c977f67b8e8eba89fa542a0a017a7a01587a01547a6f94937a0281007aa6887a015479a9887a015679a988015d7a01597a6e94907a017b7aa6887a015979a9887a015b79a988016c7a01687a015f7a6f94947a01757aa6887a015f79a98801617a7a016279a9887a016479a9887a016679a9887a016879a9886d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d785379ad53798201378878adabadad785379ad537982013b8878adabadad785379ad537982013b8878adabadad785379ad537982013b8878adabadad785379ad537982013b8878adabadad785379ad537982013b8878adabadad785379ad537982013b8878adabadad785379ad537982013b8878adabadad785379ad537982013b8878adabadad2102e70513d2cdb4c058f7047c3ca4edbedb3c312254a908ae6e22803a0c643e9d56ac"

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

end TagLevel9

end Gate
