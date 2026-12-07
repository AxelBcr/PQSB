/-
TagFirstNear77: the candidate with tags over groups, checked first, interleaved, given as its bytes. Written by
`gate-proof/check/tagfirst_instance.py` from the builder; do not edit by hand.

The row near77 of `research/tagfirst/levels/near.json` on the branch `tagfirst-levels` of
veilgets/test-pqsb-stuff (the lock nearest the shipped level 77), with the published spend leaving at most 4 arrangements.
Built by `ilock.script_of` through `irun.ILock` (research/tagfirst/ilock.py of commit 33dbd7b with this repository's qsb2, the files of tagfirst-import (5de2bce), read from pqai-btc-everything/implementation-app) from the public test label 'tagfirst check'.
Its secrets follow from that label: a test lock, never to be funded.

2,036 bytes, schedule `AllBlClllllf` with joins `424`, 9 positions that ask [57, 59, 59, 59, 59, 59, 59, 59, 59] bytes,
82 commitments, 3 groups. The events are those of `ilock.events`.

`bytes_eq` and `parse_eq` are checked by Lean's kernel, which runs the model's script and the parser of
`TagFirstBytes.lean` on these bytes (`decide +kernel`, no axiom). `ok` is what `tlock_sound` asks of the schedule,
also by the kernel. `sound` is `tag_bytes_chain` for them.
-/
import GateProof.TagFirstCases

namespace Gate

namespace TagFirstNear77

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
    h "620b22254eaad0dc0aa3aee13249855beac6aac9",
    h "539cd376598c0e688bb73a7ef126447774333531",
    h "56b428a72f2c57e54d8528d6fa613d6207cf4e7e",
    h "183f8008eb4ffd9fb1b2f83c9178e3e29072f65c",
    h "0594e1cefa7297c829a03e4ba931c406c7a13202",
    h "662ca511e8c88eb1b2198fb36ab3b26db3475ba0",
    h "419d9e10cab1986eaaacdd225bc6b1ae03e1c865",
    h "dda2dd65bdc10463520549b0ac29bb0c2a90bca0",
    h "ce2222f55062ba087ff29e305589e97b380dd52e",
    h "b6d97f859a3ca4e42295f79c2c90f5e0af118923",
    h "380a01044f0da12211531252dc592630bb7a1f80",
    h "4b1b0c748b2e3c24090042218207a0b955c7ba64",
    h "81f70f9c42990b03046ab8c2398d316f3b6d2248",
    h "206dd29133477b708ec80524a867dce803790758",
    h "996e462c8843221c20fe06f763a41b185087c72b",
    h "5686b0d3bcf3db315e0497f36e20627a64049ba9",
    h "738696ddd1400bbcaa33bc94cefab7fc5f3ae9b7",
    h "59800dc8e3102cb21a16820f87088b1813424a21",
    h "f6f41b748ace5c02af42f70d1745d126555ab47d",
    h "9f2c2aac9f3437674080647af9f5d06b84bc89de",
    h "2428ee90d3cb0fcd098b87a0b615eb4deb8da395",
    h "116083ab3a3b03abb389446eaa1a75f7a8274a04",
    h "c15bb2d8369f84ef31f4cf9bf91f9048d05a27c5",
    h "8356a965e5c441afde9bbe5e465019ece8a7a200",
    h "11209f14ba6a04a75c280758e55a102fe1da6e38",
    h "d5898a1c5e07081da4985bb1c51499ef111b9927",
    h "ebd386e6e99bd35b084611dd22e31f5984cafeb7",
    h "9d32ab8b241f96e6ad3b6a35e829e8f03b2c6643",
    h "010e3802c4956336f298590df8c229b62156c998",
    h "c2914260e6408d48b3d2698db4c9f1fa098d4cd3",
    h "6ae10a7f094a7033aec2af428c89d30903e110f4",
    h "16b066c266e09ecdbd8a5d4e1356697a5aeb4447",
    h "78a2e099407251686a89067da187f5918be45edd",
    h "c8713029d9a7f7468756fb719c636d8c6bc5b1cd",
    h "f41a08a9fc5435cc8724bbd49992599bde06844e",
    h "af4c05954eaa096520c1825dcfecec4bd896f1e7",
    h "89a4f36f47f45df6922b6a74f4b7da03b5bfea16",
    h "62cbd1965adf1d32d2baf9f48a6e5553d1dbbc3f",
    h "b0bea7add1e9ed5351a8f25ff5d54f00ca48da33",
    h "7851c62faa974b3ad292b269660d89ecc1259dc2",
    h "f70da33546f9758436f180a3358a2c260c5d2a0e",
    h "bfb5b5ded3c4ae0e18a913afa6325f53bb301ae0",
    h "eab6c488ceacace678fa2586d800c6f08ad6ca86",
    h "987175e79919330adbcc9a54021819fd0e5a818f",
    h "8da2b2314cfef7cb6843749c6348bd0a8853d971",
    h "51ed219bc8e12d51611cb3f925ae59c388c38890",
    h "25ddef15e3d51c69ea98f19780286a8004c24752",
    h "0d3151c7dc1400fa00714781e4fb0a485b47e02e",
    h "11fb53f71a715c017fc6f14df6fa081fa73e4344",
    h "2f17636fd635078897d018c1dbf864e0c961b183",
    h "242656c948dfca0430fefaeb22533c8ad281e538",
    h "c707c3108c2d5f2cf5172cd4c3ff31528cd65c3b",
    h "bd1a114cc082b037b8bbdba48d5fe206ca3482ff",
    h "9ed2395500f5fee5b06772e668662db0d7696435",
    h "d15a6addf6d4713ca8f3478fc9ab3baf46435230",
    h "daa013194507dd783565d534d41985fc48c63d62",
    h "4856da2feb553c867d8e9503389d9a9904b06cd1",
    h "00dcbb69266f9581cd41a1feadc0884f01941e0c",
    h "5a4d02832ad28659719f4ce58ddd738a196c3ce9",
    h "d86efaa28565e75286272d667130383962fb2750",
    h "1de8c67a7e93eecf227d25b25e1b9517d152cef0",
    h "36dccf977189d427ed472cd9be464e1b2bf3651f",
    h "d894a6ec4c6b1feed51dad7c2d75a5ddfccaa618",
    h "751c587fa929fb6bc85ebcdf2581fa884b041a35",
    h "9b36bf57031c35c8898b30f819c06221f49a6c75",
    h "ccaf5c6f985315fe0cceb751d2fe08936f18fe40",
    h "be516269af76c0c2cb14cb73028b8a04d15ee10a",
    h "80ba54365044710de80f0e87df111b06d0d90a64",
    h "e577b4564d6ca33d946b71e154511e6c7745b6e7",
    h "e718b73908adf30296d8e96ea859807182129c2e",
    h "5e109b00b96603630d524e72215785aade1ef7ae",
    h "86ccb44f028e72a90f5bd9a20ff110fa6e6ccf9f",
    h "feac2de826552b40b6c454e12c6d4ebae63c3c2f",
    h "071e53f9692b8e56865c486e06638f5a3f9de58f",
    h "37a9990d15572e2552d762aafd02b0071440c08f",
    h "79ae1c4487a90798f6b56698a8c60f74329e30be",
    h "0f3f4bbea979db54ca514cd263f36e05af84e8ef",
    h "7742557052bd1441d9662ddb80fd63c8fed8099e",
    h "c4ea733940f20d8f225db04ede229cd1dafea742",
    h "a5d317ada8b50d1b4aadff93934d8bdff6ed3d87",
    h "2664a6cf41f11ecb9c2594884e369b54fe41a50b",
    h "d2d5562f6f47726be3534938246c18a823c1a81b"]
  ngroups := 3
  evs := [.grp 0 4 [7, 1, 0], .look 0 2 0, .look 0 1 1, .grp 1 2 [6, 2], .look 1 1 2, .grp 2 4 [5, 4, 3], .look 2 2 3, .look 2 1 4, .look 2 0 5, .look 1 0 6, .look 0 0 7, .free 8]
  gates := [⟨false, 57⟩, ⟨false, 59⟩, ⟨false, 59⟩, ⟨false, 59⟩, ⟨false, 59⟩, ⟨false, 59⟩, ⟨false, 59⟩, ⟨false, 59⟩, ⟨false, 59⟩]
  fresh := h "02a4fc550b79c1c33aa5877aa0fcfaa7b3428255601d0a6f5bfbfc942ae51e4554"

/-- The bytes of the script, as `ilock.script_of` builds them. -/
def script : Bytes := h "14620b22254eaad0dc0aa3aee13249855beac6aac914539cd376598c0e688bb73a7ef1264477743335311456b428a72f2c57e54d8528d6fa613d6207cf4e7e14183f8008eb4ffd9fb1b2f83c9178e3e29072f65c140594e1cefa7297c829a03e4ba931c406c7a1320214662ca511e8c88eb1b2198fb36ab3b26db3475ba014419d9e10cab1986eaaacdd225bc6b1ae03e1c86514dda2dd65bdc10463520549b0ac29bb0c2a90bca014ce2222f55062ba087ff29e305589e97b380dd52e14b6d97f859a3ca4e42295f79c2c90f5e0af11892314380a01044f0da12211531252dc592630bb7a1f80144b1b0c748b2e3c24090042218207a0b955c7ba641481f70f9c42990b03046ab8c2398d316f3b6d224814206dd29133477b708ec80524a867dce80379075814996e462c8843221c20fe06f763a41b185087c72b145686b0d3bcf3db315e0497f36e20627a64049ba914738696ddd1400bbcaa33bc94cefab7fc5f3ae9b71459800dc8e3102cb21a16820f87088b1813424a2114f6f41b748ace5c02af42f70d1745d126555ab47d149f2c2aac9f3437674080647af9f5d06b84bc89de142428ee90d3cb0fcd098b87a0b615eb4deb8da39514116083ab3a3b03abb389446eaa1a75f7a8274a0414c15bb2d8369f84ef31f4cf9bf91f9048d05a27c5148356a965e5c441afde9bbe5e465019ece8a7a2001411209f14ba6a04a75c280758e55a102fe1da6e3814d5898a1c5e07081da4985bb1c51499ef111b992714ebd386e6e99bd35b084611dd22e31f5984cafeb7149d32ab8b241f96e6ad3b6a35e829e8f03b2c664314010e3802c4956336f298590df8c229b62156c99814c2914260e6408d48b3d2698db4c9f1fa098d4cd3146ae10a7f094a7033aec2af428c89d30903e110f41416b066c266e09ecdbd8a5d4e1356697a5aeb44471478a2e099407251686a89067da187f5918be45edd14c8713029d9a7f7468756fb719c636d8c6bc5b1cd14f41a08a9fc5435cc8724bbd49992599bde06844e14af4c05954eaa096520c1825dcfecec4bd896f1e71489a4f36f47f45df6922b6a74f4b7da03b5bfea161462cbd1965adf1d32d2baf9f48a6e5553d1dbbc3f14b0bea7add1e9ed5351a8f25ff5d54f00ca48da33147851c62faa974b3ad292b269660d89ecc1259dc214f70da33546f9758436f180a3358a2c260c5d2a0e14bfb5b5ded3c4ae0e18a913afa6325f53bb301ae014eab6c488ceacace678fa2586d800c6f08ad6ca8614987175e79919330adbcc9a54021819fd0e5a818f148da2b2314cfef7cb6843749c6348bd0a8853d9711451ed219bc8e12d51611cb3f925ae59c388c388901425ddef15e3d51c69ea98f19780286a8004c24752140d3151c7dc1400fa00714781e4fb0a485b47e02e1411fb53f71a715c017fc6f14df6fa081fa73e4344142f17636fd635078897d018c1dbf864e0c961b18314242656c948dfca0430fefaeb22533c8ad281e53814c707c3108c2d5f2cf5172cd4c3ff31528cd65c3b14bd1a114cc082b037b8bbdba48d5fe206ca3482ff149ed2395500f5fee5b06772e668662db0d769643514d15a6addf6d4713ca8f3478fc9ab3baf4643523014daa013194507dd783565d534d41985fc48c63d62144856da2feb553c867d8e9503389d9a9904b06cd11400dcbb69266f9581cd41a1feadc0884f01941e0c145a4d02832ad28659719f4ce58ddd738a196c3ce914d86efaa28565e75286272d667130383962fb2750141de8c67a7e93eecf227d25b25e1b9517d152cef01436dccf977189d427ed472cd9be464e1b2bf3651f14d894a6ec4c6b1feed51dad7c2d75a5ddfccaa61814751c587fa929fb6bc85ebcdf2581fa884b041a35149b36bf57031c35c8898b30f819c06221f49a6c7514ccaf5c6f985315fe0cceb751d2fe08936f18fe4014be516269af76c0c2cb14cb73028b8a04d15ee10a1480ba54365044710de80f0e87df111b06d0d90a6414e577b4564d6ca33d946b71e154511e6c7745b6e714e718b73908adf30296d8e96ea859807182129c2e145e109b00b96603630d524e72215785aade1ef7ae1486ccb44f028e72a90f5bd9a20ff110fa6e6ccf9f14feac2de826552b40b6c454e12c6d4ebae63c3c2f14071e53f9692b8e56865c486e06638f5a3f9de58f1437a9990d15572e2552d762aafd02b0071440c08f1479ae1c4487a90798f6b56698a8c60f74329e30be140f3f4bbea979db54ca514cd263f36e05af84e8ef147742557052bd1441d9662ddb80fd63c8fed8099e14c4ea733940f20d8f225db04ede229cd1dafea74214a5d317ada8b50d1b4aadff93934d8bdff6ed3d87142664a6cf41f11ecb9c2594884e369b54fe41a50b14d2d5562f6f47726be3534938246c18a823c1a81b01757a01587a01547a6f94947a0281007aa6887a015479a9887a015679a988016c7a01597a6e94907a017b7aa6887a015979a98801657a01617a015d7a6f94947a01777aa6887a015d79a9887a015f79a9887a016179a9887a016379a9887a016579a98801677a7a016879a9886d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d785379ad53798201398878adabadad785379ad537982013b8878adabadad785379ad537982013b8878adabadad785379ad537982013b8878adabadad785379ad537982013b8878adabadad785379ad537982013b8878adabadad785379ad537982013b8878adabadad785379ad537982013b8878adabadad785379ad537982013b8878adabadad2102a4fc550b79c1c33aa5877aa0fcfaa7b3428255601d0a6f5bfbfc942ae51e4554ac"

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

end TagFirstNear77

end Gate
