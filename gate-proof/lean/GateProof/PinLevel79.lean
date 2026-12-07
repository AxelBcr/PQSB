/-
PinLevel79: the P2WSH lock with pins, given as its bytes. Written by `gate-proof/check/chain_instance.py`
from the bytes alone; do not edit by hand.

Level 79 of `qsb2/p2wsh_pins.py`, branch `pqai-btc-pins` at commit 36660a8, built by
`script_of(coms, pub, limits, k)` from the public test label 'p2wsh pins check'. Its
secrets follow from that label: a test lock, never to be funded.

2,176 bytes, 8 gates that ask [56, 59, 59, 59, 59, 59, 59, 59] bytes, 88 commitments, pins at the first 6
positions, no clamp, no separator between gates (the chain).

`bytes_eq` and `parse_eq` are checked by Lean's kernel, which runs the model's script and the
parser of `PinsBytes.lean` on these bytes (`decide +kernel`, no axiom). `sound` is
`pin_bytes_chain` for them.
-/
import GateProof.PinsBytes

namespace Gate

namespace PinLevel79

/-- A hex digit, lower case. -/
def hd (c : Char) : ℕ := if c.toNat ≤ 57 then c.toNat - 48 else c.toNat - 87

/-- Bytes from hex digits, two at a time. -/
def hx : List Char → Bytes
  | a :: b :: rest => UInt8.ofNat (hd a * 16 + hd b) :: hx rest
  | _ => []

def h (s : String) : Bytes := hx s.toList

/-- The lock, as read from the bytes. -/
def lock : PinLock where
  pool := [
    h "0e35f891d0e15255f67b2af3387fb10aa48674d3",
    h "7dfceeb74e325b6b27ca405e99cac7391bc6694a",
    h "530d7c57293aa32615e8ce6736320c52ec731807",
    h "06d8b2a74e65e2d20f89911d5386f1c9b069fa62",
    h "74d47ac4453f3e4bbcbc6c18efd484a0b7ab6cdd",
    h "0c39844452608841099e70bbad93f090bbf79b36",
    h "e8f5898266bb5d4eb6686ffca637e4117a14cfb0",
    h "77413448b018ecb4c12904f1161c10d3f6bbc642",
    h "e8c30f17f4fb7b8e6f67780d5df7d5241fc66a7b",
    h "006189f04d654bb97909415c85c74832d5a345a7",
    h "eb561771b1bd5a3e6cd06a35327f7c52e0cce51a",
    h "c7fff179f547af1759060c579232a70a1d283949",
    h "4e61ba89fa8f1badc7601089a41cf53d710c83b6",
    h "ee1fe79c3327707f29f7ccaf37232a8552a71454",
    h "cdee5eb6ed3c00cad52c23df0de69e98e7ccceff",
    h "346a86dda88856483a681656c318274c16911ec4",
    h "961323d8758a1e7e28e2e008a78f28bd4b0a599a",
    h "3d43c0637014d875c53a95abd42135bd24afbea6",
    h "a03625879b4cb867568598ae04599d00e219d9c7",
    h "3d53e94629d40bcfea9e856a4a8a99ca9ff14a45",
    h "de8112ada82d41d0ce358a8b29f98606af9ff294",
    h "6b0a8c0d6e7dbdb56c7605f3ffe7d7c8d469d483",
    h "63246de0fb3cd30f37086a4b8673d321097a9152",
    h "ebcb912d239be25f85a16ddc0877996ca3610216",
    h "da81851783f047b6d77e998c8cea14de824c1c7f",
    h "6314622847dd079fd6d1e11b3ab849f1ab133d37",
    h "4b7b14961a422f2efc55a223f5b7443b73af16d5",
    h "ccab8f51792010fc34d3c7612b5bf6b33e09ed47",
    h "895fa7be9dcf2f9a0969e85e44c80e02e3bf3fe5",
    h "bb7c3bb9e95cbf0ad110064c224cc723e1216e29",
    h "8ad2c325c0456f1760fba633d22004621b176e2c",
    h "269de99bdd83705bd6d3b147642130ba8b341686",
    h "829ad6daa19a169300a082a3f1384e5759a7c4b4",
    h "ee2464e3ba3e471dda52e4597f802dc5d4f5eb26",
    h "a5ebe907b77614ef1dd138aac1cea043f3319d15",
    h "3923d6d9ca5184bbda75ddc01228dd1f8ec13dc2",
    h "5f3c1737331912938fea386b772f4e1394d75f87",
    h "2af8c3ab45e5ff5a9e13706ea72c499e09f8a144",
    h "8dc36d0f267979ae9ac2394088017c5eebc41365",
    h "86ea658858ac8f40b4c9f6fd14e45b0cf41e67c5",
    h "a5022d35b4afe3ee979301c91b1f20e0e4ebeec9",
    h "da8058004abb4806a0907d9b265fb09f99942c9d",
    h "383a98650867d0dcae853cd74be567156fc5f455",
    h "16200fba47c1a488bd3b1f11c2ebe6ed67d91d4f",
    h "d7eb666d48031720342c52bedcd114654f4cf31c",
    h "3190e4467184ca246079366c3f85e9958be11859",
    h "f6cd15cee066ac80bcd9cb06cd6c77e36881af8b",
    h "cf6592db9d78864279f8bb1cc24d640c04410c5c",
    h "2eee962cb16f72bc2c222a28db97a6a02922c76e",
    h "2ab3dbe7772856c3a776c4ede02617980a86659e",
    h "22a9c7e33554aeb737871bee2c54592431094d83",
    h "9c7cdf2c4b37f184179e71b86ec8acc328c603d9",
    h "9622ef5ee992bb6c22c855f78c40c37171e4745b",
    h "35254cd71f9c1cf6b0a08bca46f2cfeb670003cc",
    h "f987fdd5c98e7a3e71e0e6036191196725a98e6b",
    h "25ace8e5357dc5fe37c02b614053c17b3153be80",
    h "ee7862ece3a8fa14df043b0cdb4dcf0fd34deeb2",
    h "4f66ac818dbe1673acf946021f18a0214fbba571",
    h "31e6c11983486935746b52257ec4bb9643c5d238",
    h "1d028d9c0f6d11f829c7563fd049a958e4406670",
    h "f21214ee46502be9b84a5d0fd9c23cfb1c3fe101",
    h "7ed393c63fee1f044884be5f194e8d5caa04a3a4",
    h "754a4d74b33682c1875b19530d85d4fe2cbcd6cf",
    h "f88dda670c05a9a3df9c799b14b6876d8cf49dd3",
    h "202f298515682f9e86cd157857bab21beaf37315",
    h "fbf112a9a47c77565c974d200c53c7b737cc074b",
    h "563fb0034acf7afe20ff9cd867db94e5c4ff7649",
    h "40313b04fa30a60810de3f315504a046124c9430",
    h "eaf545bc688b5c504e55ade371745929bb8ce979",
    h "008e4c601ab317f82298bb3a1fcf55ffd18e5c59",
    h "867ff587ec0e21adff9eb85eb3fc97ea8a9f855e",
    h "936510c09125fb1a49d68e6bdb018861a7a375e0",
    h "9e56600dadee6003694c7afa172c61cd7f2cac0c",
    h "ebbe8e074a06521abdf6b692f0945af324b14286",
    h "dac9d8e5b366b62e40691dd8f86057414eab0865",
    h "3a4bae50c3a17fb20323882286fb66728384db63",
    h "aee5aa15da485915587ef3816d14bfcc4ec423e7",
    h "85085b4e7b99febe3b629cdc0cb04d225d7b6347",
    h "91195c23880837b8eb41bee6f2b82b8ab76edb40",
    h "052fb7a59083de9a625ca6e47b434541e0867f30",
    h "f777ff0985c516df8d1c4ef1d100e73bcadda8d7",
    h "f8ae58779eac1b31bfcc964074a325d77456d15b",
    h "3b697e68f3469d26009145784bc498e4ba9807f0",
    h "46ec68f620dcb1107e0ed0c70bcb53e83e64feb8",
    h "875112eda78140dca1718a1c7f3a996e30ea98f4",
    h "b362f74a7dce3b28656dc1ce69772e4e2cb6de36",
    h "93075eef27c31db6f30cae0e44f94b89618c8658",
    h "4fbe207241af4f025532e3fb35efa8a1d79df815"]
  k := 6
  gates := [⟨false, 56⟩, ⟨false, 59⟩, ⟨false, 59⟩, ⟨false, 59⟩, ⟨false, 59⟩, ⟨false, 59⟩, ⟨false, 59⟩, ⟨false, 59⟩]
  fresh := h "0381cb5ba8ffa11bcf3999311d4b7d6ab7c7bd7d44681a79f57b98119000a064dc"

/-- The bytes of the script. -/
def script : Bytes := h "140e35f891d0e15255f67b2af3387fb10aa48674d3147dfceeb74e325b6b27ca405e99cac7391bc6694a14530d7c57293aa32615e8ce6736320c52ec7318071406d8b2a74e65e2d20f89911d5386f1c9b069fa621474d47ac4453f3e4bbcbc6c18efd484a0b7ab6cdd140c39844452608841099e70bbad93f090bbf79b3614e8f5898266bb5d4eb6686ffca637e4117a14cfb01477413448b018ecb4c12904f1161c10d3f6bbc64214e8c30f17f4fb7b8e6f67780d5df7d5241fc66a7b14006189f04d654bb97909415c85c74832d5a345a714eb561771b1bd5a3e6cd06a35327f7c52e0cce51a14c7fff179f547af1759060c579232a70a1d283949144e61ba89fa8f1badc7601089a41cf53d710c83b614ee1fe79c3327707f29f7ccaf37232a8552a7145414cdee5eb6ed3c00cad52c23df0de69e98e7ccceff14346a86dda88856483a681656c318274c16911ec414961323d8758a1e7e28e2e008a78f28bd4b0a599a143d43c0637014d875c53a95abd42135bd24afbea614a03625879b4cb867568598ae04599d00e219d9c7143d53e94629d40bcfea9e856a4a8a99ca9ff14a4514de8112ada82d41d0ce358a8b29f98606af9ff294146b0a8c0d6e7dbdb56c7605f3ffe7d7c8d469d4831463246de0fb3cd30f37086a4b8673d321097a915214ebcb912d239be25f85a16ddc0877996ca361021614da81851783f047b6d77e998c8cea14de824c1c7f146314622847dd079fd6d1e11b3ab849f1ab133d37144b7b14961a422f2efc55a223f5b7443b73af16d514ccab8f51792010fc34d3c7612b5bf6b33e09ed4714895fa7be9dcf2f9a0969e85e44c80e02e3bf3fe514bb7c3bb9e95cbf0ad110064c224cc723e1216e29148ad2c325c0456f1760fba633d22004621b176e2c14269de99bdd83705bd6d3b147642130ba8b34168614829ad6daa19a169300a082a3f1384e5759a7c4b414ee2464e3ba3e471dda52e4597f802dc5d4f5eb2614a5ebe907b77614ef1dd138aac1cea043f3319d15143923d6d9ca5184bbda75ddc01228dd1f8ec13dc2145f3c1737331912938fea386b772f4e1394d75f87142af8c3ab45e5ff5a9e13706ea72c499e09f8a144148dc36d0f267979ae9ac2394088017c5eebc413651486ea658858ac8f40b4c9f6fd14e45b0cf41e67c514a5022d35b4afe3ee979301c91b1f20e0e4ebeec914da8058004abb4806a0907d9b265fb09f99942c9d14383a98650867d0dcae853cd74be567156fc5f4551416200fba47c1a488bd3b1f11c2ebe6ed67d91d4f14d7eb666d48031720342c52bedcd114654f4cf31c143190e4467184ca246079366c3f85e9958be1185914f6cd15cee066ac80bcd9cb06cd6c77e36881af8b14cf6592db9d78864279f8bb1cc24d640c04410c5c142eee962cb16f72bc2c222a28db97a6a02922c76e142ab3dbe7772856c3a776c4ede02617980a86659e1422a9c7e33554aeb737871bee2c54592431094d83149c7cdf2c4b37f184179e71b86ec8acc328c603d9149622ef5ee992bb6c22c855f78c40c37171e4745b1435254cd71f9c1cf6b0a08bca46f2cfeb670003cc14f987fdd5c98e7a3e71e0e6036191196725a98e6b1425ace8e5357dc5fe37c02b614053c17b3153be8014ee7862ece3a8fa14df043b0cdb4dcf0fd34deeb2144f66ac818dbe1673acf946021f18a0214fbba5711431e6c11983486935746b52257ec4bb9643c5d238141d028d9c0f6d11f829c7563fd049a958e440667014f21214ee46502be9b84a5d0fd9c23cfb1c3fe101147ed393c63fee1f044884be5f194e8d5caa04a3a414754a4d74b33682c1875b19530d85d4fe2cbcd6cf14f88dda670c05a9a3df9c799b14b6876d8cf49dd314202f298515682f9e86cd157857bab21beaf3731514fbf112a9a47c77565c974d200c53c7b737cc074b14563fb0034acf7afe20ff9cd867db94e5c4ff76491440313b04fa30a60810de3f315504a046124c943014eaf545bc688b5c504e55ade371745929bb8ce97914008e4c601ab317f82298bb3a1fcf55ffd18e5c5914867ff587ec0e21adff9eb85eb3fc97ea8a9f855e14936510c09125fb1a49d68e6bdb018861a7a375e0149e56600dadee6003694c7afa172c61cd7f2cac0c14ebbe8e074a06521abdf6b692f0945af324b1428614dac9d8e5b366b62e40691dd8f86057414eab0865143a4bae50c3a17fb20323882286fb66728384db6314aee5aa15da485915587ef3816d14bfcc4ec423e71485085b4e7b99febe3b629cdc0cb04d225d7b63471491195c23880837b8eb41bee6f2b82b8ab76edb4014052fb7a59083de9a625ca6e47b434541e0867f3014f777ff0985c516df8d1c4ef1d100e73bcadda8d714f8ae58779eac1b31bfcc964074a325d77456d15b143b697e68f3469d26009145784bc498e4ba9807f01446ec68f620dcb1107e0ed0c70bcb53e83e64feb814875112eda78140dca1718a1c7f3a996e30ea98f414b362f74a7dce3b28656dc1ce69772e4e2cb6de361493075eef27c31db6f30cae0e44f94b89618c8658144fbe207241af4f025532e3fb35efa8a1d79df8150158797a015a79a98801577a7a015b7aa688015a797a015c79a98801597a51937a015d7aa688015c797a015e79a988015b7a52937a015f7aa688015e797a016079a988015d7a53937a01617aa6880160797a016279a988015f7a54937a01637aa6880162797a016479a98801617a55937a01657aa68801647a7a016579a98801677a7a016879a9886d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d785379ad53798201388878adabadad785379ad537982013b8878adabadad785379ad537982013b8878adabadad785379ad537982013b8878adabadad785379ad537982013b8878adabadad785379ad537982013b8878adabadad785379ad537982013b8878adabadad785379ad537982013b8878adabadad210381cb5ba8ffa11bcf3999311d4b7d6ab7c7bd7d44681a79f57b98119000a064dcac"

/-- The model writes these bytes. -/
theorem bytes_eq : lock.bytes = script := by decide +kernel

/-- The parser reads these bytes as the model's script. -/
theorem parse_eq : pparse script = some (lock.prefixOps.map POp.norm, lock.rest.norm) := by
  decide +kernel

theorem valid : lock.Valid := by unfold PinLock.Valid; decide +kernel

/-- Every commitment has 20 bytes: contract 4 makes it no number and contract 5 no key. -/
theorem len20 : ∀ c ∈ lock.pool, c.length = 20 := by decide +kernel

theorem chain : ∀ g ∈ lock.gates, g.first = false := by decide +kernel

theorem shape : lock.k = 6 ∧ lock.gates.length = 8 ∧ lock.pool.length = 88 := by
  decide +kernel

/-- **Every witness that these bytes accept,** for every environment under contract 3's companion
and contracts 4 and 5, every function `rip` for `OP_RIPEMD160`, and the first three contracts as
every statement about a script: for each position an index, the gate's items and, at the first 6,
a tag, and a last item; the indexes run `pinRun` on the 88 commitments in the order of the
stack, each position taking the hash of its opening and each pinned one the `rip` of its tag; these
14 entries with some rest are a rearrangement of the pool; every gate's four checks hold and
`T` has exactly the gate's length; the last item verifies under the key; the 9 script codes
are pairwise different; and gate `i` takes the places `i` and `i + 1`. -/
theorem sound {n : ℕ} [Fact n.Prime] {Ty : Type} (E : Env n Ty) (rip : Bytes → Bytes)
    (hnumb : NumberBytes E) (hlong : LongNumberContract E) (hkey : KeyLengthContract E)
    (w : List Bytes) (hacc : PinBytesAccept E rip script w) :
    ∃ idx tags ds rs last left sepEnd, w = pflat lock.k 0 idx tags rs ++ [last] ∧
      idx.length = lock.gates.length ∧ tags.length = lock.k ∧
      List.Forall₂ (fun x d => E.numOf x = some d) idx ds ∧
      pinRun lock.k 0 lock.pool.reverse ds =
        some (rs.map fun r => E.hash160 r.H, tags.map rip, left) ∧
      ((rs.map fun r => E.hash160 r.H) ++ tags.map rip ++ left).Perm lock.pool ∧
      PGatesRun E lock.gatesOff 0 lock.gates rs sepEnd ∧ CheckSig E sepEnd last lock.fresh ∧
      ((chainPlaces 0 rs).map fun p => script.drop p).Pairwise (· ≠ ·) ∧
      (∀ (i : ℕ) (r : PRead), rs[i]? = some r →
        (chainPlaces 0 rs)[i]? = some r.posX ∧ (chainPlaces 0 rs)[i + 1]? = some r.posY) :=
  pin_bytes_chain E rip hnumb hlong hkey lock script parse_eq valid len20 chain w hacc

end PinLevel79

end Gate
