/-
PinLevel91: the P2WSH lock with pins, given as its bytes. Written by `gate-proof/check/chain_instance.py`
from the bytes alone; do not edit by hand.

The layout of the paper's third SegWit profile (bound 2^-91.42), `PinLock.generate((54, 59, 59, 59, 59, 59, 59, 59), 110, 4)` of
`qsb2/p2wsh_pins.py`, branch `pqai-btc-pins` at commit 36660a8; it is not in `LEVELS`. Built by
`script_of(coms, pub, limits, k)` from the public test label 'p2wsh pins check'. Its
secrets follow from that label: a test lock, never to be funded.

2,629 bytes, 8 gates that ask [54, 59, 59, 59, 59, 59, 59, 59] bytes, 110 commitments, pins at the first 4
positions, no clamp, no separator between gates (the chain).

`bytes_eq` and `parse_eq` are checked by Lean's kernel, which runs the model's script and the
parser of `PinsBytes.lean` on these bytes (`decide +kernel`, no axiom). `sound` is
`pin_bytes_chain` for them.
-/
import GateProof.PinsBytes

namespace Gate

namespace PinLevel91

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
    h "e212efdf3386398157de85993c36a82c9b421e68",
    h "a6fe1092ad3d27c7a17c91753220cdc9c5f03605",
    h "4d6df9aab41cbeb6d918d76838954947fbd123e3",
    h "ca00fa0595ce84aad42301798e6cf11f26148111",
    h "d0c808fc3a8c80c4eb2d156511f104158a4be17c",
    h "7a80aa07547992b3702c5f4121ce29af576dd16a",
    h "8efa2c5becb505b5553de02d1bb077b7bd448492",
    h "fa761499544e098c3b2fe4902eb40caff877ea95",
    h "f8c8e02b57e621679da4af11dac943b641ae915f",
    h "2ec08a3cb5dac787531e5b3446fdf63d42ce740f",
    h "bcf86850c99dee09046dee38e34a7c633a6bd86d",
    h "b8dbae94357f82fdcaa279a4f1a5776535f23c9a",
    h "c62d7ae4dedc7cc3684a846f7ad543eeb284c929",
    h "adee491d06b00014be7c13614ad9abad18f3db0c",
    h "a64e565545d7c1064e35188d46c5e51641977734",
    h "43e11f91945fbb02c4b56033d4613cdfde706142",
    h "c527abf4e75ae622955fb562dd1ea935f85a0470",
    h "6cf2e9c5baaf441a0a579f3ad3d73e06010011eb",
    h "1ae40cf1b11ebfbcb510f6018189b033d4f76644",
    h "450cef88184c3ab4642c4b8744235b591e521477",
    h "d6a82353b055cd48fea74f0e6fd31314bbfffada",
    h "01c47acd4fd62c6bce19adf8514d262f2ecbf121",
    h "a1f84f3ebc62f705eddc02b4fe4a5277565150fd",
    h "8ae19d506f582f9f5d42ee754859497bbfd292e6",
    h "d43852ec63fce672a95bea466a4d900f3b69428b",
    h "094b781018a5645efe36cf1a5f1c9cf5160a9745",
    h "83b6e4ff877e5490c6e6d810434950f7f46c6c3f",
    h "cfe34c5b89a61e4fb7d9cd7365c301694d73fbf8",
    h "e9ad9153dc7d1316156a785231a89026c714a3f9",
    h "f944e7b31f0d040f28b7dc4e8faf182739977ae8",
    h "8fe1b710a6a36100b7eedf3d717ecfbb40c0dee8",
    h "265bd22e8344f81e930668002c18d4affb108a10",
    h "10fd93faa389db7f0b21cdcb7dc0526a36f13098",
    h "d02675faeef37e1b00574c757efd85ebbd2a292e",
    h "3bd019b771f53f97c64bedc49b1ef3708e62a881",
    h "b7cecc88c7b2e98592eb45df3299cf922986ac55",
    h "1fc0acd623793b4e1aebb73d5400493bd17008e6",
    h "2f5ad4844872a3e3e035998252a5e84f49f8d132",
    h "395b8311ecbaad181d31c82c775a89ac66be9b97",
    h "e8225486c8c9794559130bdbf2df024fa30d6999",
    h "825075c4d7cfeec6eeea5bc5f51f96a4405b4f76",
    h "370204bdedbd5478f3712769187db07a84268ca5",
    h "bb6978f36299e9bb07ce6cd5163525d6575ffdd6",
    h "e91df858248f35e94ae58183ecdf83c8cd5aa515",
    h "09ec6863b1eeb0fc1806a20a4ddfdabeb11f2963",
    h "b6d4a1bc829474caf82c7a7d911bd1bf831602d0",
    h "54800046732f97e4c47742b34ed9a4d1ce1b769f",
    h "b3dfcfd9cb83ebe6596279ceaa1c6bde7af42773",
    h "49a9d043695b15438e3d6d068053f08c77e591d3",
    h "e599e2a57f439488a1b33d7a25bcb633d83401db",
    h "b24f8d20d2e44935b63b3d6117856defd460ca83",
    h "96b20cca2880af39f57ca15924ab17279c050cf6",
    h "06e974fb7ef4ed40db89b06e59b0a974a1c51e1b",
    h "b36aa25ee206e44508451ec20a498cd8f5407f18",
    h "b9a25b7e4e8ff4e354685f9d6aadfc2c1ce53372",
    h "249cb383b3c538220d9ab95ec4abec035056ac10",
    h "93b895ddf6b8e5172cf6fe09b6a515dfb83277fa",
    h "0d205a1764abda05fdff0983655edd008a12db25",
    h "28c32423d40616e0287c66e9cb8385bb76461547",
    h "752b4678e2353135a7348bf81706efd6ed5cbb7b",
    h "66ebdd1ce5e9bdbd9ef227ee8cfe37513abb1b80",
    h "4bc53da182321d64920541f28c2862e032e93226",
    h "33f45cacaf61d63218482e69c7b1b50f36a18288",
    h "72678dddf88c856faea0a3d6622d15c77b7de8e5",
    h "63b5754b19003093ab28679b6b4866975fde55a6",
    h "d6f985692e47df313266e9931fca2ba7063f2696",
    h "1da58106626692935b7932b722eee37d36d248c1",
    h "5975f801586e3dd361f12aa2d8ef5b97bf99a714",
    h "aa88901635f79d37b5b6fdf07a1ad447d284d51e",
    h "735312fdd886b71092c8677122e39ee663153ef5",
    h "fd9b69ec5636d6ab37c7ed84ad007991506ad0d8",
    h "595c6d6e70f576b14d211bedfe35099f7eb3972f",
    h "42ba0a1870c393ef86d0ba1c32fcc84e52bcfed2",
    h "6ab59725a99279dd96592270ad8b9bda50c4fb32",
    h "522c488f4d3773c16b07a4c85ca036d5ac111148",
    h "53db468cc84e4d34a684e8c173e565db7b430bb3",
    h "21fe589086f2536f43892c5df9f23d3bf2bc49d7",
    h "3c3ba563b12dc71c1047a1b3b882f2ec6c225324",
    h "c1b289fb7092bd6a7f6134a2e8463fc510dac846",
    h "982734312c25de45896f99fc8372600255f839b2",
    h "a5631566a52206465cbb9720f5899762077d60aa",
    h "470ebe17653914c762d024b30aeeff408fef808d",
    h "012968d1b4e42615a7593008210fad94d6eb0649",
    h "2d5c3e2efe821379ba1aa6a70db34a9a6f349556",
    h "b341b315b637e7873d913b70f4751ccc09b6223a",
    h "bc0d88539819c050a9af3c38b23758c48e091116",
    h "b9505e7b147affbb669fd033e6ef07d5feab158c",
    h "53fca5494470900a001010ff0518a946e9e35da1",
    h "d2535e7341096a985f60bb4dd95ef603ad568cd7",
    h "d6e9689093c9c2daf4db380cdc1248dcc4c1c14d",
    h "42e0302fe519596c85947041fb092b1bc214ba7e",
    h "1222e74d2a00b178cbc77f2fc73c9f203ba5ab37",
    h "0c2fd8ecef067759ffe2fc57a2bf3593a5e640e2",
    h "359df730bddc808a1f1087ffc66370f4052516b2",
    h "436e333106ed13ae3abe89265ca75ca548e151c3",
    h "7cc6954ee42dd4ab36fb1d894c3694f0ea7c1822",
    h "367aa073c8f88eded819a539e95e6d054558502b",
    h "7187bb3bb7629f86e4825287dad3f52315e7108b",
    h "4f748d659cf7317e1a02c6017ad65d5cccb3a67f",
    h "4e36a5c02eaea7aaec4185002265927b8887e67d",
    h "7fa33adf844cf0ede0f5426242c3b1f2dfb8c945",
    h "ec37f15212b61f02848fae7a22778f3408886bb0",
    h "414a744f9c9b2d7f6433d82c53c96e3ebb7ff575",
    h "85aeb78a7f2b0116c258a01bdd35e79347bf2308",
    h "f2e95ec3717e8805182ef57c2398e773f280cca3",
    h "19e07999ee4b4dc045d7fde056b54b1428e73def",
    h "3dbf40e0578b9e027dda0f1b91cd1513da6bffc1",
    h "2c1db2791d1c9c06c80e60b7022a97165e1008c5",
    h "bb2fb35beac1a522c43f935fe88982df610cec6f",
    h "78b232bca8bdaf12764cd18f1c680ea229939746"]
  k := 4
  gates := [⟨false, 54⟩, ⟨false, 59⟩, ⟨false, 59⟩, ⟨false, 59⟩, ⟨false, 59⟩, ⟨false, 59⟩, ⟨false, 59⟩, ⟨false, 59⟩]
  fresh := h "0369f85d7ad6ba6d645d6b8c377349a89c873f0bd25f0714c543815a384d4d66d1"

/-- The bytes of the script. -/
def script : Bytes := h "14e212efdf3386398157de85993c36a82c9b421e6814a6fe1092ad3d27c7a17c91753220cdc9c5f03605144d6df9aab41cbeb6d918d76838954947fbd123e314ca00fa0595ce84aad42301798e6cf11f2614811114d0c808fc3a8c80c4eb2d156511f104158a4be17c147a80aa07547992b3702c5f4121ce29af576dd16a148efa2c5becb505b5553de02d1bb077b7bd44849214fa761499544e098c3b2fe4902eb40caff877ea9514f8c8e02b57e621679da4af11dac943b641ae915f142ec08a3cb5dac787531e5b3446fdf63d42ce740f14bcf86850c99dee09046dee38e34a7c633a6bd86d14b8dbae94357f82fdcaa279a4f1a5776535f23c9a14c62d7ae4dedc7cc3684a846f7ad543eeb284c92914adee491d06b00014be7c13614ad9abad18f3db0c14a64e565545d7c1064e35188d46c5e516419777341443e11f91945fbb02c4b56033d4613cdfde70614214c527abf4e75ae622955fb562dd1ea935f85a0470146cf2e9c5baaf441a0a579f3ad3d73e06010011eb141ae40cf1b11ebfbcb510f6018189b033d4f7664414450cef88184c3ab4642c4b8744235b591e52147714d6a82353b055cd48fea74f0e6fd31314bbfffada1401c47acd4fd62c6bce19adf8514d262f2ecbf12114a1f84f3ebc62f705eddc02b4fe4a5277565150fd148ae19d506f582f9f5d42ee754859497bbfd292e614d43852ec63fce672a95bea466a4d900f3b69428b14094b781018a5645efe36cf1a5f1c9cf5160a97451483b6e4ff877e5490c6e6d810434950f7f46c6c3f14cfe34c5b89a61e4fb7d9cd7365c301694d73fbf814e9ad9153dc7d1316156a785231a89026c714a3f914f944e7b31f0d040f28b7dc4e8faf182739977ae8148fe1b710a6a36100b7eedf3d717ecfbb40c0dee814265bd22e8344f81e930668002c18d4affb108a101410fd93faa389db7f0b21cdcb7dc0526a36f1309814d02675faeef37e1b00574c757efd85ebbd2a292e143bd019b771f53f97c64bedc49b1ef3708e62a88114b7cecc88c7b2e98592eb45df3299cf922986ac55141fc0acd623793b4e1aebb73d5400493bd17008e6142f5ad4844872a3e3e035998252a5e84f49f8d13214395b8311ecbaad181d31c82c775a89ac66be9b9714e8225486c8c9794559130bdbf2df024fa30d699914825075c4d7cfeec6eeea5bc5f51f96a4405b4f7614370204bdedbd5478f3712769187db07a84268ca514bb6978f36299e9bb07ce6cd5163525d6575ffdd614e91df858248f35e94ae58183ecdf83c8cd5aa5151409ec6863b1eeb0fc1806a20a4ddfdabeb11f296314b6d4a1bc829474caf82c7a7d911bd1bf831602d01454800046732f97e4c47742b34ed9a4d1ce1b769f14b3dfcfd9cb83ebe6596279ceaa1c6bde7af427731449a9d043695b15438e3d6d068053f08c77e591d314e599e2a57f439488a1b33d7a25bcb633d83401db14b24f8d20d2e44935b63b3d6117856defd460ca831496b20cca2880af39f57ca15924ab17279c050cf61406e974fb7ef4ed40db89b06e59b0a974a1c51e1b14b36aa25ee206e44508451ec20a498cd8f5407f1814b9a25b7e4e8ff4e354685f9d6aadfc2c1ce5337214249cb383b3c538220d9ab95ec4abec035056ac101493b895ddf6b8e5172cf6fe09b6a515dfb83277fa140d205a1764abda05fdff0983655edd008a12db251428c32423d40616e0287c66e9cb8385bb7646154714752b4678e2353135a7348bf81706efd6ed5cbb7b1466ebdd1ce5e9bdbd9ef227ee8cfe37513abb1b80144bc53da182321d64920541f28c2862e032e932261433f45cacaf61d63218482e69c7b1b50f36a182881472678dddf88c856faea0a3d6622d15c77b7de8e51463b5754b19003093ab28679b6b4866975fde55a614d6f985692e47df313266e9931fca2ba7063f2696141da58106626692935b7932b722eee37d36d248c1145975f801586e3dd361f12aa2d8ef5b97bf99a71414aa88901635f79d37b5b6fdf07a1ad447d284d51e14735312fdd886b71092c8677122e39ee663153ef514fd9b69ec5636d6ab37c7ed84ad007991506ad0d814595c6d6e70f576b14d211bedfe35099f7eb3972f1442ba0a1870c393ef86d0ba1c32fcc84e52bcfed2146ab59725a99279dd96592270ad8b9bda50c4fb3214522c488f4d3773c16b07a4c85ca036d5ac1111481453db468cc84e4d34a684e8c173e565db7b430bb31421fe589086f2536f43892c5df9f23d3bf2bc49d7143c3ba563b12dc71c1047a1b3b882f2ec6c22532414c1b289fb7092bd6a7f6134a2e8463fc510dac84614982734312c25de45896f99fc8372600255f839b214a5631566a52206465cbb9720f5899762077d60aa14470ebe17653914c762d024b30aeeff408fef808d14012968d1b4e42615a7593008210fad94d6eb0649142d5c3e2efe821379ba1aa6a70db34a9a6f34955614b341b315b637e7873d913b70f4751ccc09b6223a14bc0d88539819c050a9af3c38b23758c48e09111614b9505e7b147affbb669fd033e6ef07d5feab158c1453fca5494470900a001010ff0518a946e9e35da114d2535e7341096a985f60bb4dd95ef603ad568cd714d6e9689093c9c2daf4db380cdc1248dcc4c1c14d1442e0302fe519596c85947041fb092b1bc214ba7e141222e74d2a00b178cbc77f2fc73c9f203ba5ab37140c2fd8ecef067759ffe2fc57a2bf3593a5e640e214359df730bddc808a1f1087ffc66370f4052516b214436e333106ed13ae3abe89265ca75ca548e151c3147cc6954ee42dd4ab36fb1d894c3694f0ea7c182214367aa073c8f88eded819a539e95e6d054558502b147187bb3bb7629f86e4825287dad3f52315e7108b144f748d659cf7317e1a02c6017ad65d5cccb3a67f144e36a5c02eaea7aaec4185002265927b8887e67d147fa33adf844cf0ede0f5426242c3b1f2dfb8c94514ec37f15212b61f02848fae7a22778f3408886bb014414a744f9c9b2d7f6433d82c53c96e3ebb7ff5751485aeb78a7f2b0116c258a01bdd35e79347bf230814f2e95ec3717e8805182ef57c2398e773f280cca31419e07999ee4b4dc045d7fde056b54b1428e73def143dbf40e0578b9e027dda0f1b91cd1513da6bffc1142c1db2791d1c9c06c80e60b7022a97165e1008c514bb2fb35beac1a522c43f935fe88982df610cec6f1478b232bca8bdaf12764cd18f1c680ea229939746016e797a017079a988016d7a7a01717aa6880170797a017279a988016f7a51937a01737aa6880172797a017479a98801717a52937a01757aa6880174797a017679a98801737a53937a01777aa68801767a7a017779a98801797a7a017a79a988017c7a7a017d79a988017f7a7a02800079a9886d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d785379ad53798201368878adabadad785379ad537982013b8878adabadad785379ad537982013b8878adabadad785379ad537982013b8878adabadad785379ad537982013b8878adabadad785379ad537982013b8878adabadad785379ad537982013b8878adabadad785379ad537982013b8878adabadad210369f85d7ad6ba6d645d6b8c377349a89c873f0bd25f0714c543815a384d4d66d1ac"

/-- The model writes these bytes. -/
theorem bytes_eq : lock.bytes = script := by decide +kernel

/-- The parser reads these bytes as the model's script. -/
theorem parse_eq : pparse script = some (lock.prefixOps.map POp.norm, lock.rest.norm) := by
  decide +kernel

theorem valid : lock.Valid := by unfold PinLock.Valid; decide +kernel

/-- Every commitment has 20 bytes: contract 4 makes it no number and contract 5 no key. -/
theorem len20 : ∀ c ∈ lock.pool, c.length = 20 := by decide +kernel

theorem chain : ∀ g ∈ lock.gates, g.first = false := by decide +kernel

theorem shape : lock.k = 4 ∧ lock.gates.length = 8 ∧ lock.pool.length = 110 := by
  decide +kernel

/-- **Every witness that these bytes accept,** for every environment under contract 3's companion
and contracts 4 and 5, every function `rip` for `OP_RIPEMD160`, and the first three contracts as
every statement about a script: for each position an index, the gate's items and, at the first 4,
a tag, and a last item; the indexes run `pinRun` on the 110 commitments in the order of the
stack, each position taking the hash of its opening and each pinned one the `rip` of its tag; these
12 entries with some rest are a rearrangement of the pool; every gate's four checks hold and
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

end PinLevel91

end Gate
