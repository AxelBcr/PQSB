/-
TagFirstNear64: the candidate with tags over groups, checked first, interleaved, given as its bytes. Written by
`gate-proof/check/tagfirst_instance.py` from the builder; do not edit by hand.

The row near64 of `research/tagfirst/levels/near.json` on the branch `tagfirst-levels` of
veilgets/test-pqsb-stuff (the lock nearest the shipped level 64), with the published spend leaving at most 1 arrangement.
Built by `ilock.script_of` through `irun.ILock` (research/tagfirst/ilock.py of commit 33dbd7b with this repository's qsb2, the files of tagfirst-import (5de2bce), read from pqai-btc-everything/implementation-app) from the public test label 'tagfirst check'.
Its secrets follow from that label: a test lock, never to be funded.

2,686 bytes, schedule `AllBlCllllf` with joins `422`, 8 positions that ask [58, 59, 59, 59, 59, 59, 59, 59] bytes,
113 commitments, 3 groups. The events are those of `ilock.events`.

`bytes_eq` and `parse_eq` are checked by Lean's kernel, which runs the model's script and the parser of
`TagFirstBytes.lean` on these bytes (`decide +kernel`, no axiom). `ok` is what `tlock_sound` asks of the schedule,
also by the kernel. `sound` is `tag_bytes_chain` for them.
-/
import GateProof.TagFirstCases

namespace Gate

namespace TagFirstNear64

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
    h "052a90e389c8b30ef18988eacd5e7aa8148450ca",
    h "c94b939f879945a2bfced0f96ec12f84b79c97ba",
    h "ecc6875737f96500a403979df7e8303363d78e8d",
    h "e55fbaddd21deffede9916d9020040af6d445e35",
    h "12d1da6f86732409d3c6ce84e7272f9572b0ae2e",
    h "142c3a33d903f251c3bd51df52084755a5fec75b",
    h "191b60713931c1647aec55f4c5a0c01ff2b84869",
    h "2e1d7de664ed7047b3837614632bb9a63822f1a9",
    h "87493bbe3cda5cc2a3a32894f95fcf909ecb76b1",
    h "7e755d3a86be2786acdb2449e178626fa39e9f7e",
    h "31bb0b5ffc1a41ac75443994b7769c3a8d203bad",
    h "2893cd9d09521aff48ee5e7d42f8d79691b6b416",
    h "1a4f6cbda5f6e7891b540b7bf7a95d8639a6fac9",
    h "0e4c9a49f82be23e1def6d24ec37d80b012b484e",
    h "7db08ee614bb3fbbf16a449567df863f1070d7fe",
    h "8442fee8b57ac663acb569b5bfe51b3195d3a8e0",
    h "53ebea29a54285b9e0debf209a7bb7155a0016a8",
    h "8b85c7010cf1494a46aae311fc7981131f654cd1",
    h "41ff8f043eca73c8f4ed221c60ae1a82c8614c47",
    h "4165b84c7b39c03135f001b942fa4ec4bd6de09c",
    h "6c94d224b631e4f9686ce1428eb46ccaf3799c22",
    h "385d59a7f55159e6003d1911d0e5dccf729a63fd",
    h "cdc3ca3b477ef633caaad5f779bea621533e4f55",
    h "3a364e152a73781b9d1b60f6888c9314ceaec485",
    h "66ffc10a895173019658a8a31e461bf737541410",
    h "3bc08e9a6996e3f5c76ee50f17afa90ec496a5e1",
    h "f79b371aecc86f177bb9717052b809af80edb910",
    h "9007096179eda3d7ea9acf5bfa277424d07308fe",
    h "03c0aef1fd574ffbc2b73cb6632debbebf2c97c3",
    h "34f1a19e355ec32ee46bbed65dc6eac60a36d841",
    h "3f15db818b4d3c4d6448b2e7b4fadf379d9c8aa3",
    h "5f6f598eaabe8889d24ea53ab3289ad6ecd4e1d9",
    h "655e2074ef7621142868110c3057e49f9f1323f9",
    h "acc2db3b922f51ee58ce569cf5fbe1d03b0e27b4",
    h "b44d71972e8405535a9114df6e0c1694b181a97b",
    h "095602bca7dafece10e276ff7cd2e7abaeeec4b5",
    h "2641a7032ccd36befd50e38f1b35899aee031f3f",
    h "a4d8fea3c02b8bafdc73d78ad754c5cdf4e3d2b4",
    h "f8439efe60c83e606dde97fe38fa566defba6080",
    h "28ef20ebdeed877cf7b2bcdcbdda58340c2dc4a4",
    h "76d4e56f600f73a52f3d279d121320e5464a7fce",
    h "84754c76df967abaea867066390f7ca441ba0bf6",
    h "a026cbc3255af62a8a8d037a801bee0d3004ac79",
    h "f44663433c280b17583f637bebc4121b22f93fb0",
    h "bc0e4cd72d275099fc531a6c3d73e8e53ec53242",
    h "0719a0c2c21c3f9d2c327dfa77e739d2636c8fb3",
    h "dd0255e506e243e3b12f2c9bef0792877275f8e7",
    h "da302e51a010dd2a488b6cee1bad7f87e8f19079",
    h "c35208316ecefd106e8a11eef80b3b9f56245922",
    h "dbee5549937b1141665491628ca30fd8eb6ecf85",
    h "91577e259adc4ba347cb4ab7237d0ea030698e1a",
    h "3effd7687bdb4d6ee9987ede199709436aa5aff0",
    h "7b89f076c31f4f92380297ef2b73d2b2bfc92c46",
    h "8aa85e1be661fa76b8c50dd3dc879e0f6dad07cf",
    h "5b39e9ac454e518eb78611e96c83b0015c69e9be",
    h "3887d5d0c5661b508796ebb2e2b1b582c0615e37",
    h "4f9cd482bea8d5e1c62fa09c867d66a438e07646",
    h "20b3565b0bab0537b31712d960961e341b7be585",
    h "88999c8c4a72cee876c84aa4cb5e571b81b9ff08",
    h "6d5aa8c1efd923c506487c53a9c8047730f0005d",
    h "a01b60313f6a56ea1ce301d62ce4392eb5d93f74",
    h "93887543e1c426f08b706402b90246a3533b30f6",
    h "2c6fe713a9cd68189b68d196c840dd343b773e27",
    h "ce5a5aad3ada16e8f0a7f0ee94e752e5877cf457",
    h "f6a88dca26248068de9b1af53aa88f5773ea003d",
    h "ab1986f57b70968558a6e195cfa2558be727a77a",
    h "ed9da903afa43408de126600ece2be397b752461",
    h "a066c986de8c9d2c77d1ca16ff86ac106c373259",
    h "04a527e6a7b067e5df66b2a62108aa7bab8312a8",
    h "8a275f5108445f3475e828ec37962fd869db88df",
    h "905d58e80f4837b673315aaad664463b04f1af16",
    h "cdfae971641ef8279844374a476e1a2dd830fd63",
    h "b631018b9a5a30b742a11bd743a9101d2d11a4ff",
    h "de5cdad33b8b75373ff47812053fdf6994bc1775",
    h "094b7324a4adae863c21cfa170473c0d3bab6ad1",
    h "9d71ab43a02d6d5dfd2cb5c8a612d6a147a09e27",
    h "d9ef2e981fb946ecb84d3f8d932099f9b5626a14",
    h "d266e89e229ca74ea7ca2eeeefe20b10b7ede528",
    h "d2dd9cadba8683ad1d0514044c9b0b0b263383cd",
    h "eec9cc432488fb145f114e7a1155e8039ca95530",
    h "fe580e2756735d9be0a28bfc79039dcf8da510ea",
    h "1c7024ec0744296c13c7a9a3e609043f312f54e8",
    h "37f0f55b644f5642c5c3811111ede0263e3b88cb",
    h "56fb768fa89594bc88d7bc930983d2d515c0f1e4",
    h "14ed7d5cf26f3076237fd295edce2f8f02a75d72",
    h "8061791513baae3bb5bd6b2581fe3e37fa5fd53c",
    h "64e4c9c2f4fbe12f023db17b2645ee1d54b20ed3",
    h "07ace1af4d50e47141ed103fc97507a2bb0ccb6f",
    h "75bdce138f2cae051a0341800205a179f99ce569",
    h "b532882af74808e655e8947bc44f61914fabfdb4",
    h "ebfc7f531cf8ce962d93ea2a02f101e31da93ad7",
    h "bb430cc3de7d1c781d92a65e94d33b52289caa62",
    h "c6b1d67e10b83be5470378fa1768d104be78d3e1",
    h "be4ca5aaf191d36e055d653d1c4b71c765cdaa88",
    h "0a3dd0405827967508923370c4ef8fca4f01239e",
    h "2cd09b54d14d3bf126d9728ec7fb2445db915e27",
    h "de374e709d737da6e1e2473726770db5172610e3",
    h "98913fd919dc0f460e22e0eec8b7a7f5be3399c9",
    h "ad57fd0cc648bcc637125bb0121b199ce3ce905b",
    h "b49174ac69b25ae401cea66d102ccbdfa59f44a8",
    h "c3c09780b0e9041fc2c8da796e673868b8761aa4",
    h "496e01cd0bbe2e5573a85579a0e217a59f25720a",
    h "f9db43d9248eb9cfe3057f5b81754cfbbbbe288b",
    h "ab441c83d8d12c55b9c5b190f8193de07d34b7da",
    h "ede526970bd4322a714a3873abcd44697510f67e",
    h "2a4743c035628b0268e8e65f7d54a4a88f5f13b5",
    h "ae1791581d71df5ab7be1ed165ed0b51f1d42c06",
    h "5fb021afbac81410028141bb179a52d889c03600",
    h "bf98a3bbdda7b0ef7bcbd7badc0c99a6fb168b49",
    h "88574cfaf3675e67ac5034c75682e98d23552df7",
    h "37caa9bfb9bda65fc6d57043326197fcc2baa98e",
    h "15ca2a0085c27cb00a058e66293c8877ad6da3e6",
    h "d8ffff827e9ecc2d36060a2c593960f2768cb7f5"]
  ngroups := 3
  evs := [.grp 0 4 [6, 1, 0], .look 0 2 0, .look 0 1 1, .grp 1 2 [5, 2], .look 1 1 2, .grp 2 2 [4, 3], .look 2 1 3, .look 2 0 4, .look 1 0 5, .look 0 0 6, .free 7]
  gates := [⟨false, 58⟩, ⟨false, 59⟩, ⟨false, 59⟩, ⟨false, 59⟩, ⟨false, 59⟩, ⟨false, 59⟩, ⟨false, 59⟩, ⟨false, 59⟩]
  fresh := h "031f09c32a35dd4d04ac8ab4c27bf56ad83e8da34d8ef4dcc15425a92f36a56bd7"

/-- The bytes of the script, as `ilock.script_of` builds them. -/
def script : Bytes := h "14052a90e389c8b30ef18988eacd5e7aa8148450ca14c94b939f879945a2bfced0f96ec12f84b79c97ba14ecc6875737f96500a403979df7e8303363d78e8d14e55fbaddd21deffede9916d9020040af6d445e351412d1da6f86732409d3c6ce84e7272f9572b0ae2e14142c3a33d903f251c3bd51df52084755a5fec75b14191b60713931c1647aec55f4c5a0c01ff2b84869142e1d7de664ed7047b3837614632bb9a63822f1a91487493bbe3cda5cc2a3a32894f95fcf909ecb76b1147e755d3a86be2786acdb2449e178626fa39e9f7e1431bb0b5ffc1a41ac75443994b7769c3a8d203bad142893cd9d09521aff48ee5e7d42f8d79691b6b416141a4f6cbda5f6e7891b540b7bf7a95d8639a6fac9140e4c9a49f82be23e1def6d24ec37d80b012b484e147db08ee614bb3fbbf16a449567df863f1070d7fe148442fee8b57ac663acb569b5bfe51b3195d3a8e01453ebea29a54285b9e0debf209a7bb7155a0016a8148b85c7010cf1494a46aae311fc7981131f654cd11441ff8f043eca73c8f4ed221c60ae1a82c8614c47144165b84c7b39c03135f001b942fa4ec4bd6de09c146c94d224b631e4f9686ce1428eb46ccaf3799c2214385d59a7f55159e6003d1911d0e5dccf729a63fd14cdc3ca3b477ef633caaad5f779bea621533e4f55143a364e152a73781b9d1b60f6888c9314ceaec4851466ffc10a895173019658a8a31e461bf737541410143bc08e9a6996e3f5c76ee50f17afa90ec496a5e114f79b371aecc86f177bb9717052b809af80edb910149007096179eda3d7ea9acf5bfa277424d07308fe1403c0aef1fd574ffbc2b73cb6632debbebf2c97c31434f1a19e355ec32ee46bbed65dc6eac60a36d841143f15db818b4d3c4d6448b2e7b4fadf379d9c8aa3145f6f598eaabe8889d24ea53ab3289ad6ecd4e1d914655e2074ef7621142868110c3057e49f9f1323f914acc2db3b922f51ee58ce569cf5fbe1d03b0e27b414b44d71972e8405535a9114df6e0c1694b181a97b14095602bca7dafece10e276ff7cd2e7abaeeec4b5142641a7032ccd36befd50e38f1b35899aee031f3f14a4d8fea3c02b8bafdc73d78ad754c5cdf4e3d2b414f8439efe60c83e606dde97fe38fa566defba60801428ef20ebdeed877cf7b2bcdcbdda58340c2dc4a41476d4e56f600f73a52f3d279d121320e5464a7fce1484754c76df967abaea867066390f7ca441ba0bf614a026cbc3255af62a8a8d037a801bee0d3004ac7914f44663433c280b17583f637bebc4121b22f93fb014bc0e4cd72d275099fc531a6c3d73e8e53ec53242140719a0c2c21c3f9d2c327dfa77e739d2636c8fb314dd0255e506e243e3b12f2c9bef0792877275f8e714da302e51a010dd2a488b6cee1bad7f87e8f1907914c35208316ecefd106e8a11eef80b3b9f5624592214dbee5549937b1141665491628ca30fd8eb6ecf851491577e259adc4ba347cb4ab7237d0ea030698e1a143effd7687bdb4d6ee9987ede199709436aa5aff0147b89f076c31f4f92380297ef2b73d2b2bfc92c46148aa85e1be661fa76b8c50dd3dc879e0f6dad07cf145b39e9ac454e518eb78611e96c83b0015c69e9be143887d5d0c5661b508796ebb2e2b1b582c0615e37144f9cd482bea8d5e1c62fa09c867d66a438e076461420b3565b0bab0537b31712d960961e341b7be5851488999c8c4a72cee876c84aa4cb5e571b81b9ff08146d5aa8c1efd923c506487c53a9c8047730f0005d14a01b60313f6a56ea1ce301d62ce4392eb5d93f741493887543e1c426f08b706402b90246a3533b30f6142c6fe713a9cd68189b68d196c840dd343b773e2714ce5a5aad3ada16e8f0a7f0ee94e752e5877cf45714f6a88dca26248068de9b1af53aa88f5773ea003d14ab1986f57b70968558a6e195cfa2558be727a77a14ed9da903afa43408de126600ece2be397b75246114a066c986de8c9d2c77d1ca16ff86ac106c3732591404a527e6a7b067e5df66b2a62108aa7bab8312a8148a275f5108445f3475e828ec37962fd869db88df14905d58e80f4837b673315aaad664463b04f1af1614cdfae971641ef8279844374a476e1a2dd830fd6314b631018b9a5a30b742a11bd743a9101d2d11a4ff14de5cdad33b8b75373ff47812053fdf6994bc177514094b7324a4adae863c21cfa170473c0d3bab6ad1149d71ab43a02d6d5dfd2cb5c8a612d6a147a09e2714d9ef2e981fb946ecb84d3f8d932099f9b5626a1414d266e89e229ca74ea7ca2eeeefe20b10b7ede52814d2dd9cadba8683ad1d0514044c9b0b0b263383cd14eec9cc432488fb145f114e7a1155e8039ca9553014fe580e2756735d9be0a28bfc79039dcf8da510ea141c7024ec0744296c13c7a9a3e609043f312f54e81437f0f55b644f5642c5c3811111ede0263e3b88cb1456fb768fa89594bc88d7bc930983d2d515c0f1e41414ed7d5cf26f3076237fd295edce2f8f02a75d72148061791513baae3bb5bd6b2581fe3e37fa5fd53c1464e4c9c2f4fbe12f023db17b2645ee1d54b20ed31407ace1af4d50e47141ed103fc97507a2bb0ccb6f1475bdce138f2cae051a0341800205a179f99ce56914b532882af74808e655e8947bc44f61914fabfdb414ebfc7f531cf8ce962d93ea2a02f101e31da93ad714bb430cc3de7d1c781d92a65e94d33b52289caa6214c6b1d67e10b83be5470378fa1768d104be78d3e114be4ca5aaf191d36e055d653d1c4b71c765cdaa88140a3dd0405827967508923370c4ef8fca4f01239e142cd09b54d14d3bf126d9728ec7fb2445db915e2714de374e709d737da6e1e2473726770db5172610e31498913fd919dc0f460e22e0eec8b7a7f5be3399c914ad57fd0cc648bcc637125bb0121b199ce3ce905b14b49174ac69b25ae401cea66d102ccbdfa59f44a814c3c09780b0e9041fc2c8da796e673868b8761aa414496e01cd0bbe2e5573a85579a0e217a59f25720a14f9db43d9248eb9cfe3057f5b81754cfbbbbe288b14ab441c83d8d12c55b9c5b190f8193de07d34b7da14ede526970bd4322a714a3873abcd44697510f67e142a4743c035628b0268e8e65f7d54a4a88f5f13b514ae1791581d71df5ab7be1ed165ed0b51f1d42c06145fb021afbac81410028141bb179a52d889c0360014bf98a3bbdda7b0ef7bcbd7badc0c99a6fb168b491488574cfaf3675e67ac5034c75682e98d23552df71437caa9bfb9bda65fc6d57043326197fcc2baa98e1415ca2a0085c27cb00a058e66293c8877ad6da3e614d8ffff827e9ecc2d36060a2c593960f2768cb7f5028f007a01777a01737a6f94947a029b007aa6887a017379a9887a017579a9880286007a01787a6e94907a0295007aa6887a017879a988017f7a017b7a6e94907a0291007aa6887a017b79a9887a017d79a9887a017f79a9887a02810079a9880283007a7a02840079a9886d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d785379ad537982013a8878adabadad785379ad537982013b8878adabadad785379ad537982013b8878adabadad785379ad537982013b8878adabadad785379ad537982013b8878adabadad785379ad537982013b8878adabadad785379ad537982013b8878adabadad785379ad537982013b8878adabadad21031f09c32a35dd4d04ac8ab4c27bf56ad83e8da34d8ef4dcc15425a92f36a56bd7ac"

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

end TagFirstNear64

end Gate
