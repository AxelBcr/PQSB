/-
ChainNoClamp76: the P2WSH lock without a clamp, given as its bytes. Written by `gate-proof/check/chain_instance.py`
from the bytes alone; do not edit by hand.

Level 76 of `qsb2/p2wsh.py`, branch `pqai-btc-main` at commit 44d80c3, built by
`script_of(coms, pub, limits, clamp=False)` from the public test label 'p2wsh no clamp check'. Its
secrets follow from that label: a test lock, never to be funded.

2,861 bytes, 9 gates that ask [58, 58, 58, 58, 59, 59, 59, 59, 59] bytes, 121 commitments, no clamp, each index next to
its gate's items, no separator between gates (the chain).

`bytes_eq` and `parse_eq` are checked by Lean's kernel, which runs the model's script and the
parser on these bytes (`decide +kernel`, no axiom). `sound` is `npool_bytes_chain` of
`NoClamp.lean` for them.
-/
import GateProof.NoClamp

namespace Gate

namespace ChainNoClamp76

/-- A hex digit, lower case. -/
def hd (c : Char) : ℕ := if c.toNat ≤ 57 then c.toNat - 48 else c.toNat - 87

/-- Bytes from hex digits, two at a time. -/
def hx : List Char → Bytes
  | a :: b :: rest => UInt8.ofNat (hd a * 16 + hd b) :: hx rest
  | _ => []

def h (s : String) : Bytes := hx s.toList

/-- The lock, as read from the bytes. -/
def lock : NPoolLock where
  pool := [
    h "0c809273b5bf03d72dea004e67e6a78bc914413f",
    h "35c31d6190b7f1c897147674ca3d4a03b68b2153",
    h "52108ec9c5a6fda2ff51eeab90ce7e375b2896f2",
    h "d1d31fc3295e348ba213d680af4552304439b4e3",
    h "fd264fd13567daf87c4bd387d8477cca0ec2c2b0",
    h "53c7c7827d4a3cad925a63e40ec5867401efecfb",
    h "a15db6ffa1b2c3ab9f9969cf3d571cfed98cf8ba",
    h "235cf2e74f5dc0e180751e803aa9961edaf0e312",
    h "9f27a46ed46f743c3736bcd35482e6cb7fb7a79a",
    h "42640be20a943b054d175b7c6790a6bef092552e",
    h "bdc359ae1d23ce6a81d94c72356d8b3e8fd662de",
    h "591c779eaf9f44b80e3af974316d10b8ffcac3de",
    h "82ebe354cdb645d98d15e19bd00b1e59a3ed5c3b",
    h "705de70474b391aced67ed81e186324d774e563a",
    h "021a9531a2b78e56d981992fa1f21f0737d159c7",
    h "b2fef51b64dde267de9f42004e509684a36e6629",
    h "c40921c611ed6c3a0129d920215fbab8038e75af",
    h "cbd2c384dcf850f4edf14e3eda296b4defabcbfa",
    h "c513fd301879cfe67515779b07521150c73ef20a",
    h "9e8a290dba74aadba56547af3be372c7d07aced8",
    h "1ce2a7a2a496c560a2e36cb789f1a8b62a59d084",
    h "aec7afaa7a94a193900fe45b06a3694be85f4bed",
    h "d9aa1253abbc3c37d6a9cd42884f280c784cde6b",
    h "ee7e6d715954224ed9553d8f890b4db3a066f7dd",
    h "44b98771c9da1a7c5863f361d8791338a73fe97b",
    h "aca38242f4f6f00e334336d9a4e4b89ad49e9ac2",
    h "a6414be25e816a064e032d26ceef39928c38ad4f",
    h "de684970ac4284c742baef3c2a53b9e542092fa3",
    h "ac8fd7dfbdf4f217ff642bd82fdc8117eb3e9751",
    h "846ed82b4924cc8e805d2f3ee5ce4228085d5c0a",
    h "cfd28480a841e52ae49189e0c5cf70807e4addb2",
    h "35b3af35459ac74c6b01a3c8babe92a1932b2d70",
    h "2f2707b671cee7a62678ca4f20d895e9f9864d28",
    h "7d36bc93dc3d7d437a378a97fdccdbef006f4901",
    h "0cc7d021317b323d3871a08417938998cc6dbe28",
    h "f8c88af0a30e884272b1cec98af5a114393a3f8d",
    h "00522da1b627b9ac649f47deb63edf9bf1218b86",
    h "26dbbf3863a40a84ff99c188cefcf9f785a5668e",
    h "be53ef90c6dd3491e09a8221428d8db97205b274",
    h "1cd1467002ba1e6875f6962a71ea9354e2243c67",
    h "09379437397460e33e8225ec404f8d6180d0ee9e",
    h "92148ee1f4cbc5dd4b7db983013dd36351a9df3b",
    h "fb4fadb06c674c448a07fed0cdbb76e52ae733f3",
    h "8da97953011993554caa8ba4c2db7026c7b6c377",
    h "6fe810e5243a86a82697da12b698ef2bf4a2bdb9",
    h "553d7f4a49962d7cf52dd86096e694281cdf1674",
    h "fef0cf17b19b2f27502e96af6e8bf505d90dd940",
    h "2388c8c99bb8a3404d93d2f272feadc3f9c485ba",
    h "32470024641128553e3e7a6d34b9db912f61c2c3",
    h "cc8a4c48ea9e5199818eb247277ed095132ff871",
    h "3a436505b35c82585c3e3efa40714f92f5024d38",
    h "985043c5e3d349d2fec329875b592bbda99378d9",
    h "146023422933b5dc5cbb4d25ff44e7cca0a50675",
    h "d999408948e72774067b04b11e56cc029df4284f",
    h "4328d6dc5196fe02b4c59b22e079e510f72aa6b4",
    h "54f0bf064921944f7d5156d1aac75668839dcaa2",
    h "c514f3b56fc5a59ac7bbe727ff4e6d351731c441",
    h "c372c958c50b5281c0d6e00035f363be5d7125da",
    h "bc74bd7db17acca2fa541f011038e24ae87a2a35",
    h "8ea3f993b02705cd958a51a20822120be95061bb",
    h "eed5d43fda4c50d98c4ecbf55526a0a93f5293c6",
    h "61e0fb984805edac5058923d4d53cc0bcd7b7cab",
    h "252cd9f08219581a567cbd6175591222b28b5fc4",
    h "cb498ab32fd614afcfe75330c577c1bc337baecf",
    h "63e3ffa1bc87b2e05e639c2d0bec43854c1d9deb",
    h "59f87cbaf00238b2243de6d69237376c507eae56",
    h "ef0e7a969bdf5d6d5a96085f0785383f4ea1fcf8",
    h "4ecb8f0372dfe593a74ac20f0d2d29817276459b",
    h "bf2fc242e6f9e15f091513fdcb56c1768ebb514a",
    h "9cecbddd8f0a398c197bc1988e3796a68ac550ad",
    h "23b5e52bfd38a856aa32137533dbb8484d7cf8bb",
    h "90f3751491826ea6e8fb1f4fc1fb9fabad98157b",
    h "1b3e9b32534408ee901b29599d6fcd84b6feac95",
    h "7f830f7cf0364c71bd9baf6ece3c4349f3f90a3a",
    h "7f5a7054188ebf87af1da73083217f132a78208d",
    h "42c1268c09d8611de2f068b8d1adaf8bfd982f60",
    h "e2a8bc75ae8b450501c21d9c3b3f2b4c503f8a24",
    h "3d7833a246d6b073a6abb689e4c20f7d521bb0eb",
    h "1a993b476788a82f6974ceb551faedf24f0e3203",
    h "4dd64d61bfaacc62faad13f8d7c035f080f7d069",
    h "17efd94be3a6406056ca73f19afe2dfa7797cf17",
    h "0e8d5f3a3660ca343ef4e60960adf8a6ee6bdde9",
    h "e899425adb1aab5af682e2ffa592b9df76f43954",
    h "1de1b3cfd3cff71d995296e770e693ac3c91e2d2",
    h "daec438418e8a54fd528e45f54dedf636180cab0",
    h "a5a2d848b54c6b80f888df3992ed9dc7eb9955a6",
    h "32ad2e07bc750a5a0897ba274a3ac2178b598342",
    h "e9d66713509e88a29c693288365d269d079adcb1",
    h "c9753f93689a791b2ba47844bf94310b92e285ca",
    h "2782b6ea37080ab9b935a1500de971029035af75",
    h "142aa253163d5f993bc1c1d844d0d9c548717a9c",
    h "b0e995646c85b7b704d692c7bae46998158bdc93",
    h "b3cd3d4c8dc8fd583d9f570a6a140c00c935f996",
    h "c4c2cb670c1932867c1d7af014829e73414f61c2",
    h "fbf99b80368e1314a4870d300ec9df6e086f1b56",
    h "3849cb4c4d20a4053073f45a729e35d93d4f917a",
    h "c20bcf9b58a81c09059a29d25a91e32c1cc09378",
    h "22dfd6d3864bf275f22cf0847f2ba2849399c428",
    h "f15fbaa9110b293ab68a327d44dbb9b6f2ebea81",
    h "64d951f6106703b8aa96c39baea53757c10b3997",
    h "e1febc7451c89f1774c572fd842d276c6e438a8f",
    h "c52947b24724fda7d5432a52f4b6a3aa4967be94",
    h "327cbcf6f944d48bbee53035e38b3cbd2d08a44a",
    h "2d905b1fa49d916b58a72ef63cfb2431d3913407",
    h "2b19dfe214a7eedea6d4068de85b537650459615",
    h "a61c13e98082543d8dbd40a341049503a159ee1c",
    h "90a6184c8c76b4c21356b145f04a864373837adb",
    h "68510df5cc2b74cfce11f5cf4597cc53da5f7d16",
    h "98fac3c8542d6fc09906c78ab95752da5a284af9",
    h "014be870920d0987fb9274acaf9f1b4a1625255b",
    h "64452b418b6c1db41675ce94c46d8aca43912f0a",
    h "23a06ccd41803582f31ea6e63e0c190c74e5868a",
    h "4c5bbcb6716eb000fd770791593f9eb25b51102a",
    h "020aa546bb4bd746c4927b183401b0e5a2f1dd13",
    h "03e9f1a06c9eb6e9f0d17bb42831c90a9cc868a4",
    h "59905dbbc84c0a620adf8ba0790d09e4a38a9501",
    h "bb0609251cea21bca36c9c33730cbbf3a1751606",
    h "16224427c04f77be92b3eaae1b8221f32ab8af5b",
    h "5cb0a90cc0e93ae5934df6cc8655aa8b46fcc632",
    h "752f2ac65f01439f61ec3b0f6ec12b9f7ec2ea0f",
    h "bbdddb23859c4ff716c8ec8baa0e3254cf60f5da"]
  gates := [⟨false, 58⟩, ⟨false, 58⟩, ⟨false, 58⟩, ⟨false, 58⟩, ⟨false, 59⟩, ⟨false, 59⟩, ⟨false, 59⟩, ⟨false, 59⟩, ⟨false, 59⟩]
  fresh := h "025d0b1bbd552750ef5be91dfb45671e6cb518de43b6548298e45cb7477597a9c6"

/-- The bytes of the script. -/
def script : Bytes := h "140c809273b5bf03d72dea004e67e6a78bc914413f1435c31d6190b7f1c897147674ca3d4a03b68b21531452108ec9c5a6fda2ff51eeab90ce7e375b2896f214d1d31fc3295e348ba213d680af4552304439b4e314fd264fd13567daf87c4bd387d8477cca0ec2c2b01453c7c7827d4a3cad925a63e40ec5867401efecfb14a15db6ffa1b2c3ab9f9969cf3d571cfed98cf8ba14235cf2e74f5dc0e180751e803aa9961edaf0e312149f27a46ed46f743c3736bcd35482e6cb7fb7a79a1442640be20a943b054d175b7c6790a6bef092552e14bdc359ae1d23ce6a81d94c72356d8b3e8fd662de14591c779eaf9f44b80e3af974316d10b8ffcac3de1482ebe354cdb645d98d15e19bd00b1e59a3ed5c3b14705de70474b391aced67ed81e186324d774e563a14021a9531a2b78e56d981992fa1f21f0737d159c714b2fef51b64dde267de9f42004e509684a36e662914c40921c611ed6c3a0129d920215fbab8038e75af14cbd2c384dcf850f4edf14e3eda296b4defabcbfa14c513fd301879cfe67515779b07521150c73ef20a149e8a290dba74aadba56547af3be372c7d07aced8141ce2a7a2a496c560a2e36cb789f1a8b62a59d08414aec7afaa7a94a193900fe45b06a3694be85f4bed14d9aa1253abbc3c37d6a9cd42884f280c784cde6b14ee7e6d715954224ed9553d8f890b4db3a066f7dd1444b98771c9da1a7c5863f361d8791338a73fe97b14aca38242f4f6f00e334336d9a4e4b89ad49e9ac214a6414be25e816a064e032d26ceef39928c38ad4f14de684970ac4284c742baef3c2a53b9e542092fa314ac8fd7dfbdf4f217ff642bd82fdc8117eb3e975114846ed82b4924cc8e805d2f3ee5ce4228085d5c0a14cfd28480a841e52ae49189e0c5cf70807e4addb21435b3af35459ac74c6b01a3c8babe92a1932b2d70142f2707b671cee7a62678ca4f20d895e9f9864d28147d36bc93dc3d7d437a378a97fdccdbef006f4901140cc7d021317b323d3871a08417938998cc6dbe2814f8c88af0a30e884272b1cec98af5a114393a3f8d1400522da1b627b9ac649f47deb63edf9bf1218b861426dbbf3863a40a84ff99c188cefcf9f785a5668e14be53ef90c6dd3491e09a8221428d8db97205b274141cd1467002ba1e6875f6962a71ea9354e2243c671409379437397460e33e8225ec404f8d6180d0ee9e1492148ee1f4cbc5dd4b7db983013dd36351a9df3b14fb4fadb06c674c448a07fed0cdbb76e52ae733f3148da97953011993554caa8ba4c2db7026c7b6c377146fe810e5243a86a82697da12b698ef2bf4a2bdb914553d7f4a49962d7cf52dd86096e694281cdf167414fef0cf17b19b2f27502e96af6e8bf505d90dd940142388c8c99bb8a3404d93d2f272feadc3f9c485ba1432470024641128553e3e7a6d34b9db912f61c2c314cc8a4c48ea9e5199818eb247277ed095132ff871143a436505b35c82585c3e3efa40714f92f5024d3814985043c5e3d349d2fec329875b592bbda99378d914146023422933b5dc5cbb4d25ff44e7cca0a5067514d999408948e72774067b04b11e56cc029df4284f144328d6dc5196fe02b4c59b22e079e510f72aa6b41454f0bf064921944f7d5156d1aac75668839dcaa214c514f3b56fc5a59ac7bbe727ff4e6d351731c44114c372c958c50b5281c0d6e00035f363be5d7125da14bc74bd7db17acca2fa541f011038e24ae87a2a35148ea3f993b02705cd958a51a20822120be95061bb14eed5d43fda4c50d98c4ecbf55526a0a93f5293c61461e0fb984805edac5058923d4d53cc0bcd7b7cab14252cd9f08219581a567cbd6175591222b28b5fc414cb498ab32fd614afcfe75330c577c1bc337baecf1463e3ffa1bc87b2e05e639c2d0bec43854c1d9deb1459f87cbaf00238b2243de6d69237376c507eae5614ef0e7a969bdf5d6d5a96085f0785383f4ea1fcf8144ecb8f0372dfe593a74ac20f0d2d29817276459b14bf2fc242e6f9e15f091513fdcb56c1768ebb514a149cecbddd8f0a398c197bc1988e3796a68ac550ad1423b5e52bfd38a856aa32137533dbb8484d7cf8bb1490f3751491826ea6e8fb1f4fc1fb9fabad98157b141b3e9b32534408ee901b29599d6fcd84b6feac95147f830f7cf0364c71bd9baf6ece3c4349f3f90a3a147f5a7054188ebf87af1da73083217f132a78208d1442c1268c09d8611de2f068b8d1adaf8bfd982f6014e2a8bc75ae8b450501c21d9c3b3f2b4c503f8a24143d7833a246d6b073a6abb689e4c20f7d521bb0eb141a993b476788a82f6974ceb551faedf24f0e3203144dd64d61bfaacc62faad13f8d7c035f080f7d0691417efd94be3a6406056ca73f19afe2dfa7797cf17140e8d5f3a3660ca343ef4e60960adf8a6ee6bdde914e899425adb1aab5af682e2ffa592b9df76f43954141de1b3cfd3cff71d995296e770e693ac3c91e2d214daec438418e8a54fd528e45f54dedf636180cab014a5a2d848b54c6b80f888df3992ed9dc7eb9955a61432ad2e07bc750a5a0897ba274a3ac2178b59834214e9d66713509e88a29c693288365d269d079adcb114c9753f93689a791b2ba47844bf94310b92e285ca142782b6ea37080ab9b935a1500de971029035af7514142aa253163d5f993bc1c1d844d0d9c548717a9c14b0e995646c85b7b704d692c7bae46998158bdc9314b3cd3d4c8dc8fd583d9f570a6a140c00c935f99614c4c2cb670c1932867c1d7af014829e73414f61c214fbf99b80368e1314a4870d300ec9df6e086f1b56143849cb4c4d20a4053073f45a729e35d93d4f917a14c20bcf9b58a81c09059a29d25a91e32c1cc093781422dfd6d3864bf275f22cf0847f2ba2849399c42814f15fbaa9110b293ab68a327d44dbb9b6f2ebea811464d951f6106703b8aa96c39baea53757c10b399714e1febc7451c89f1774c572fd842d276c6e438a8f14c52947b24724fda7d5432a52f4b6a3aa4967be9414327cbcf6f944d48bbee53035e38b3cbd2d08a44a142d905b1fa49d916b58a72ef63cfb2431d3913407142b19dfe214a7eedea6d4068de85b53765045961514a61c13e98082543d8dbd40a341049503a159ee1c1490a6184c8c76b4c21356b145f04a864373837adb1468510df5cc2b74cfce11f5cf4597cc53da5f7d161498fac3c8542d6fc09906c78ab95752da5a284af914014be870920d0987fb9274acaf9f1b4a1625255b1464452b418b6c1db41675ce94c46d8aca43912f0a1423a06ccd41803582f31ea6e63e0c190c74e5868a144c5bbcb6716eb000fd770791593f9eb25b51102a14020aa546bb4bd746c4927b183401b0e5a2f1dd131403e9f1a06c9eb6e9f0d17bb42831c90a9cc868a41459905dbbc84c0a620adf8ba0790d09e4a38a950114bb0609251cea21bca36c9c33730cbbf3a17516061416224427c04f77be92b3eaae1b8221f32ab8af5b145cb0a90cc0e93ae5934df6cc8655aa8b46fcc63214752f2ac65f01439f61ec3b0f6ec12b9f7ec2ea0f14bbdddb23859c4ff716c8ec8baa0e3254cf60f5da01797a7a017a79a988017c7a7a017d79a988017f7a7a02800079a9880282007a7a02830079a9880285007a7a02860079a9880288007a7a02890079a988028b007a7a028c0079a988028e007a7a028f0079a9880291007a7a02920079a9886d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d785379ad537982013a8878adabadad785379ad537982013a8878adabadad785379ad537982013a8878adabadad785379ad537982013a8878adabadad785379ad537982013b8878adabadad785379ad537982013b8878adabadad785379ad537982013b8878adabadad785379ad537982013b8878adabadad785379ad537982013b8878adabadad21025d0b1bbd552750ef5be91dfb45671e6cb518de43b6548298e45cb7477597a9c6ac"

/-- The model writes these bytes. -/
theorem bytes_eq : lock.bytes = script := by decide +kernel

/-- The parser reads these bytes as the model's script. -/
theorem parse_eq : parse script = some lock.prog.norm := by decide +kernel

theorem valid : lock.Valid := by unfold NPoolLock.Valid; decide +kernel

/-- Every commitment has 20 bytes: contract 4 makes it no number and contract 5 no key. -/
theorem len20 : ∀ c ∈ lock.pool, c.length = 20 := by decide +kernel

theorem chain : ∀ g ∈ lock.gates, g.first = false := by decide +kernel

theorem shape : lock.gates.length = 9 ∧ lock.pool.length = 121 := by
  decide +kernel

/-- **Every witness that these bytes accept,** for every environment under contract 3's companion
and contracts 4 and 5, and the first three contracts as every statement about a script: the gates'
items with an index in front of each, and a last item; the openings' hashes with some rest are a
rearrangement of the 121 commitments, so no pick took an item from under the pool; every gate's
four checks hold and `T` has exactly the gate's length; the last item verifies under the key; the
10 script codes are pairwise different; and gate `i` takes the places `i` and `i + 1`. -/
theorem sound {n : ℕ} [Fact n.Prime] {Ty : Type} (E : Env n Ty) (hnumb : NumberBytes E)
    (hlong : LongNumberContract E) (hkey : KeyLengthContract E) (w : List Bytes)
    (hacc : BytesAccept E script w) :
    ∃ idx left rs last sepEnd, w = iflat idx rs ++ [last] ∧
      idx.length = lock.gates.length ∧ ((rs.map fun r => E.hash160 r.H) ++ left).Perm lock.pool ∧
      PGatesRun E lock.gatesOff 0 lock.gates rs sepEnd ∧ CheckSig E sepEnd last lock.fresh ∧
      ((chainPlaces 0 rs).map fun p => script.drop p).Pairwise (· ≠ ·) ∧
      (∀ (i : ℕ) (r : PRead), rs[i]? = some r →
        (chainPlaces 0 rs)[i]? = some r.posX ∧ (chainPlaces 0 rs)[i + 1]? = some r.posY) :=
  npool_bytes_chain E hnumb hlong hkey lock script parse_eq valid len20 chain w hacc

end ChainNoClamp76

end Gate
