/-
TagFirstLevel85: the candidate with tags over groups, checked first, interleaved, given as its bytes. Written by
`gate-proof/check/tagfirst_instance.py` from the builder; do not edit by hand.

The row of target 85 of `research/tagfirst/levels/levels.json` on the branch `tagfirst-levels` of
veilgets/test-pqsb-stuff, with the published spend leaving at most 2 arrangements.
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

namespace TagFirstLevel85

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
    h "3d1680c2338dc08a7d6dc3427961c0ee1d54defb",
    h "39779c0f25dc1e7cb58c89d03b3e368066926e29",
    h "f128ae7b20de52d6464035a28ed03d63591be129",
    h "3ec79c8a4f7ad9d16273a790f53edd03ddc7fc75",
    h "1ba607ffd2b46536e2b7d04787be2a41774ca26b",
    h "225c19e25a078cb6ff30d86f43f35413f7aef6fb",
    h "d88bb4673c8b6a4fd932c84acab3798d0a29ce80",
    h "671d12a70e6989398f7a0a61e171f4e6ebcca685",
    h "9a09c0d246f0d88c7a0e4b73aeadb284fc986595",
    h "3cbb44662e0672d760cd3b6fea9065395fb3a114",
    h "f839231855bdaa2a43154d0444766801055d287b",
    h "8127494861b3810d63d2c811d1a11ba456468b18",
    h "e8be5c51535136998bf64c34b8013ffdc6e0c74f",
    h "79e5f468015cdf1522a590baba46f3e95243ef81",
    h "b0452ea30389e45edb7dc835160900cc1eed0de2",
    h "e5e362dbbadc8f9cf5e330ace6e6bac5594083ab",
    h "269e065ccecb70946e4ebadfc8fe61f2c35c864d",
    h "3e7f71aab309196f4c746797d8dec62b3d999d7f",
    h "e41dc6f0981ddbb20ff0a23703b144c9d9de23b8",
    h "79c5990670694dcdc475626d22786125104546bf",
    h "4759b5270eb639adfa226f5bd448dc7e73155325",
    h "80c224fb84961786572511f6fca71b8ad9c29e65",
    h "6151faa9354f3c0a3a52d6e91f1a809716d8286a",
    h "2e67c15cec15a923b1e41f5097a97bee0cb67ab3",
    h "7823d1e0cb293e8fb2b7652c90698fafc9d3da49",
    h "08a562d5eb353a2121b795090efd5d7ca2fd3ead",
    h "bf76c2bf812da851045edbabbd537c3d6d1dccbf",
    h "949f224be9e883ef8290bc9e00c366b6958b837c",
    h "09c4382e11f3bdfd545a4326d3aa0aebd6b3add8",
    h "ccd2d0a0436581150023538001728d38699b0e5c",
    h "2408b4fc700bd8d85d3d049a1c076eebd9fdbec1",
    h "fa013d1a9910f13367fbe821fe6553d35e78037b",
    h "237876aed4b7c72c4c12e5df5da8b8206a21e9a2",
    h "55660dc282c7019046e24fc7c91a8c7a60d15dec",
    h "1b87cda12ff89e015b9eeb50f9084cce05f4d007",
    h "a836ba234fd227ae2223ff0a628fb667159044fd",
    h "7a614f3b617620f75397873b90f8849b09fb8e8a",
    h "bd2dd6f2075f8f054466f881dda4f97c2a9acc19",
    h "6d1e90fd6c9287b953c20fde383e3132bdc5ee87",
    h "74d691f2d9912aa34155cf589423a369f1070071",
    h "17e295b127b991b1547c88a9ae19adf82e8f6dd0",
    h "cf98e53b3a20290daefc49b8c0817860b055b46b",
    h "b0203f57c2290cdff61a8a25357bd1342818ea04",
    h "ee82b85e3dada497ec26c79d8239fd5b7c548266",
    h "713834943a37998c352cc14dab75324dfb0942e4",
    h "349a3d1184efb17e3c17dee380e25a32bb89a691",
    h "3fd9a5198bf227ddc78fb247ca7859814374144b",
    h "4b1ed593962ce7bd58dc94d43ce7e3cf8b4f812c",
    h "ce4d969bf6d0956a6e22eca8b5d27f8161bb46cf",
    h "aa622cc08e9b56012980fb36ddd7464f9c766a30",
    h "a2bcb126e2f3f3909ddef4511b48b904ec832b5a",
    h "85332d6e507e3f077b6f3346d31af0ed0a44cfb6",
    h "6a4a85752edfd3d4427d0d52500ab114f412877b",
    h "945197cc5588e35ac57b1542eac33c2e9797a899",
    h "01d539005287bf7f8b2007fe3dd119708d2f8c59",
    h "6c5aeab78da5e6d3c56b3d503a69b37a02614cc0",
    h "deb5fbb15401ed91d8563a5aef3ec60252665b54",
    h "43b2a8631fe3f0218d1779fbe3dd397231e1cb86",
    h "327601042ced4e887a5746f84d7086b2b09f0a1f",
    h "35d366d9606c61b17a565950ef270397de7a27a6",
    h "6c05de315e6fc827d7b45d7293989c9e94af0ac2",
    h "e676fe518eb7809eecdb24fccd73e42b9b0b31a1",
    h "8fa47ebe91dbf5b8b7733af0fd58c554596d6a16",
    h "b5daf6a20e493e5cd2d1deefe8bb43da9b0af143",
    h "34294c269ef81ab870f46302f9d7ef9bdb30d470",
    h "aa1960db5d9bfd7881e7288beb944573d1597b9d",
    h "36e2a93dae2d1fd5bc7223b18901b03d2e19327a",
    h "5f73b39fe99870407076e00cf69cb0bb1d82c37e",
    h "d1c8816fdd8d30b3af965b656d5d2125cc497895",
    h "bcdea2d23822092cdbd3154263d3525b9b3b638a",
    h "e2cb1c665b076c08e60862799ee0a7dbd3d7d1c7",
    h "1e301bb5f45f4bfe4f35dbe3e6eb1b0d2d7d30f7",
    h "006a0039a53f9211077e0e1944afd5769a135e0b",
    h "47a74427520ed6106738aa6e9fe236e8a9ed3c2a",
    h "73507fe06c30c0074936bbd94d0b971cf050ee9a",
    h "bf48511149ae070839851c2b8a037fb34f87c2b7",
    h "2e9105e813dd650c5c806d2a9240e03b94f4dbcd",
    h "45572a7b7efe0d194970be97db202aed1931a72d",
    h "1ae3c557964a42449fe25838e02f943a15ff132e",
    h "03a7a5fcf283db2426364ef1f8071740cbf6f758",
    h "2486df3e0b4a5aae97c4b8c3ca9dbde928ea7798",
    h "8eac9b959f3f3dfc38011e033e07383c8badb306"]
  ngroups := 3
  evs := [.grp 0 4 [7, 1, 0], .look 0 2 0, .look 0 1 1, .grp 1 2 [6, 2], .look 1 1 2, .grp 2 4 [5, 4, 3], .look 2 2 3, .look 2 1 4, .look 2 0 5, .look 1 0 6, .look 0 0 7, .free 8]
  gates := [⟨false, 56⟩, ⟨false, 59⟩, ⟨false, 59⟩, ⟨false, 59⟩, ⟨false, 59⟩, ⟨false, 59⟩, ⟨false, 59⟩, ⟨false, 59⟩, ⟨false, 59⟩]
  fresh := h "02e7037321013350848702a76d0c004055d4ebfd9723068e2ce193b7a6714125d9"

/-- The bytes of the script, as `ilock.script_of` builds them. -/
def script : Bytes := h "143d1680c2338dc08a7d6dc3427961c0ee1d54defb1439779c0f25dc1e7cb58c89d03b3e368066926e2914f128ae7b20de52d6464035a28ed03d63591be129143ec79c8a4f7ad9d16273a790f53edd03ddc7fc75141ba607ffd2b46536e2b7d04787be2a41774ca26b14225c19e25a078cb6ff30d86f43f35413f7aef6fb14d88bb4673c8b6a4fd932c84acab3798d0a29ce8014671d12a70e6989398f7a0a61e171f4e6ebcca685149a09c0d246f0d88c7a0e4b73aeadb284fc986595143cbb44662e0672d760cd3b6fea9065395fb3a11414f839231855bdaa2a43154d0444766801055d287b148127494861b3810d63d2c811d1a11ba456468b1814e8be5c51535136998bf64c34b8013ffdc6e0c74f1479e5f468015cdf1522a590baba46f3e95243ef8114b0452ea30389e45edb7dc835160900cc1eed0de214e5e362dbbadc8f9cf5e330ace6e6bac5594083ab14269e065ccecb70946e4ebadfc8fe61f2c35c864d143e7f71aab309196f4c746797d8dec62b3d999d7f14e41dc6f0981ddbb20ff0a23703b144c9d9de23b81479c5990670694dcdc475626d22786125104546bf144759b5270eb639adfa226f5bd448dc7e731553251480c224fb84961786572511f6fca71b8ad9c29e65146151faa9354f3c0a3a52d6e91f1a809716d8286a142e67c15cec15a923b1e41f5097a97bee0cb67ab3147823d1e0cb293e8fb2b7652c90698fafc9d3da491408a562d5eb353a2121b795090efd5d7ca2fd3ead14bf76c2bf812da851045edbabbd537c3d6d1dccbf14949f224be9e883ef8290bc9e00c366b6958b837c1409c4382e11f3bdfd545a4326d3aa0aebd6b3add814ccd2d0a0436581150023538001728d38699b0e5c142408b4fc700bd8d85d3d049a1c076eebd9fdbec114fa013d1a9910f13367fbe821fe6553d35e78037b14237876aed4b7c72c4c12e5df5da8b8206a21e9a21455660dc282c7019046e24fc7c91a8c7a60d15dec141b87cda12ff89e015b9eeb50f9084cce05f4d00714a836ba234fd227ae2223ff0a628fb667159044fd147a614f3b617620f75397873b90f8849b09fb8e8a14bd2dd6f2075f8f054466f881dda4f97c2a9acc19146d1e90fd6c9287b953c20fde383e3132bdc5ee871474d691f2d9912aa34155cf589423a369f10700711417e295b127b991b1547c88a9ae19adf82e8f6dd014cf98e53b3a20290daefc49b8c0817860b055b46b14b0203f57c2290cdff61a8a25357bd1342818ea0414ee82b85e3dada497ec26c79d8239fd5b7c54826614713834943a37998c352cc14dab75324dfb0942e414349a3d1184efb17e3c17dee380e25a32bb89a691143fd9a5198bf227ddc78fb247ca7859814374144b144b1ed593962ce7bd58dc94d43ce7e3cf8b4f812c14ce4d969bf6d0956a6e22eca8b5d27f8161bb46cf14aa622cc08e9b56012980fb36ddd7464f9c766a3014a2bcb126e2f3f3909ddef4511b48b904ec832b5a1485332d6e507e3f077b6f3346d31af0ed0a44cfb6146a4a85752edfd3d4427d0d52500ab114f412877b14945197cc5588e35ac57b1542eac33c2e9797a8991401d539005287bf7f8b2007fe3dd119708d2f8c59146c5aeab78da5e6d3c56b3d503a69b37a02614cc014deb5fbb15401ed91d8563a5aef3ec60252665b541443b2a8631fe3f0218d1779fbe3dd397231e1cb8614327601042ced4e887a5746f84d7086b2b09f0a1f1435d366d9606c61b17a565950ef270397de7a27a6146c05de315e6fc827d7b45d7293989c9e94af0ac214e676fe518eb7809eecdb24fccd73e42b9b0b31a1148fa47ebe91dbf5b8b7733af0fd58c554596d6a1614b5daf6a20e493e5cd2d1deefe8bb43da9b0af1431434294c269ef81ab870f46302f9d7ef9bdb30d47014aa1960db5d9bfd7881e7288beb944573d1597b9d1436e2a93dae2d1fd5bc7223b18901b03d2e19327a145f73b39fe99870407076e00cf69cb0bb1d82c37e14d1c8816fdd8d30b3af965b656d5d2125cc49789514bcdea2d23822092cdbd3154263d3525b9b3b638a14e2cb1c665b076c08e60862799ee0a7dbd3d7d1c7141e301bb5f45f4bfe4f35dbe3e6eb1b0d2d7d30f714006a0039a53f9211077e0e1944afd5769a135e0b1447a74427520ed6106738aa6e9fe236e8a9ed3c2a1473507fe06c30c0074936bbd94d0b971cf050ee9a14bf48511149ae070839851c2b8a037fb34f87c2b7142e9105e813dd650c5c806d2a9240e03b94f4dbcd1445572a7b7efe0d194970be97db202aed1931a72d141ae3c557964a42449fe25838e02f943a15ff132e1403a7a5fcf283db2426364ef1f8071740cbf6f758142486df3e0b4a5aae97c4b8c3ca9dbde928ea7798148eac9b959f3f3dfc38011e033e07383c8badb30601757a01587a01547a6f94947a0281007aa6887a015479a9887a015679a988016c7a01597a6e94907a017b7aa6887a015979a98801657a01617a015d7a6f94947a01777aa6887a015d79a9887a015f79a9887a016179a9887a016379a9887a016579a98801677a7a016879a9886d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d785379ad53798201388878adabadad785379ad537982013b8878adabadad785379ad537982013b8878adabadad785379ad537982013b8878adabadad785379ad537982013b8878adabadad785379ad537982013b8878adabadad785379ad537982013b8878adabadad785379ad537982013b8878adabadad785379ad537982013b8878adabadad2102e7037321013350848702a76d0c004055d4ebfd9723068e2ce193b7a6714125d9ac"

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

end TagFirstLevel85

end Gate
