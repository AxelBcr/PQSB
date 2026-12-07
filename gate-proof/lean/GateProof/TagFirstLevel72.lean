/-
TagFirstLevel72: the candidate with tags over groups, checked first, interleaved, given as its bytes. Written by
`gate-proof/check/tagfirst_instance.py` from the builder; do not edit by hand.

The row of target 72 of `research/tagfirst/levels/levels.json` on the branch `tagfirst-levels` of
veilgets/test-pqsb-stuff, with the published spend leaving at most 6 arrangements.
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

namespace TagFirstLevel72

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
    h "f5fce22bd255e7453e249ff66a5d014f1ed4efd0",
    h "e2a9942ff8a5162a91bca6d5feb18dd68b8ef9e8",
    h "885684783fae9bdf0a93e4ee5cd44d9344864eb2",
    h "dfb8067659a6fd0615afb5a8b8596fadff4e0b6e",
    h "3a95a832c30e4439a1dc22477b1e7e6eaf30dfdd",
    h "b0b8e6f79a228d09820ac54f61586fe39c9e5cfe",
    h "af97154feede31faf0a7265dd3dea8f03bc1e15e",
    h "bc3e1408d99f05c520e34a154d4033626dc66851",
    h "a8c476ed88a8ab6a21a1eb901464b81ddba6a7e9",
    h "18e11f92905209aaffe064acd586f3ed258c3d15",
    h "74f568a41b0d5fce4156c55817b8cef4aae84ff8",
    h "3aa49e3b40fff8d48278105e5debf307ec9f72bc",
    h "18b478f21db01c3d2bfaddac770a933349ed20d2",
    h "41b6dd6ce751f180ab917d925a1c0b62e3b0c937",
    h "9d9fed067fb60ffea8d836357192af0cdf1f1714",
    h "44bb14860195f594a03354dc2f20258a3324ce2a",
    h "c3f2115e5d9fa438e01f51bd3e37f3fb2a58b3f9",
    h "3285ce80b2ee16a524a6ed037fc6bdfd825a4966",
    h "3d67689f6113b9fdedd172f6ea5eb7790ee24c38",
    h "020ac8b4a65650ba910aa15bc36874769d4e7159",
    h "1fda7b3e3a8b6bedb68c199ca31a62534e28ebf0",
    h "8bf89aa2b5c6c6861f19aeb2ed9ddfe621f717e4",
    h "169045247665d2c1c8b4506a60b810e91948e86c",
    h "ecf67c019c6c59eeb2357c9096c51020107115fc",
    h "2392fdbf54ff16c6dd760994d99da27642de8fd0",
    h "628873978035919eb45bcb9028ecfe839d757ac1",
    h "2abf8373d56ea550b7a3a161e60366bfa5a6e8f4",
    h "d58efd8692a7330913fab989bbead73836b52a54",
    h "81667faf4e1c35a27d70e007ae9c74c862e49b7e",
    h "e07c4128aba82e36497eb582c06838130b70b07b",
    h "bf6bcd4b68d9eda784cd771655f14d0270f4cecd",
    h "fa63cbd0c3e3ad3fc71ba4868a3cb113473d8894",
    h "e5bdd0ee6f4714f23c3f8e2ac4533bb859c3680e",
    h "699e8d83341b2a9ec8380372bea66247205b4e18",
    h "4e1dc4e8f4759dbcb032e66b01752c15eff71bdd",
    h "521833e7874b946479153b5539141d48dc0b8122",
    h "15acd23ee595433116698941ede6f44d2367c278",
    h "31c902c8367baa0e96c4a760be9e6757fb9af40b",
    h "a0fce2288d0da18e8c88313b3bb84138a5f4c3c1",
    h "4decc25da30549176d5418bd43fcd3fb318b2db8",
    h "6867d50ecc11e884c10e61fd9843af3d274c3ed9",
    h "89eb6768765b2a08c00f0bd95c0a2ae9eaf37029",
    h "c6ea2acb1d897d506952ccbed61b6c18c6fed309",
    h "9ef61c8159a64e175f285601911a1342206857e4",
    h "b37e125fa63a8c236146037dde3a9b81310801ae",
    h "b4c3da562f6be249a24662a3861d26f32fbd48ed",
    h "295f765dd12c1c0f672847e40d84c36f380ee39d",
    h "9604fdaf1b01b990300a1b7764763fccf1931ff1",
    h "27e1a888f8ffab92c4f5b66fa46fda2e06b22d3f",
    h "925bfd60e22768c5b9b6033b5a778ad04e2d1848",
    h "c8f33fd5474f483d4acecd3a43a05029519a2485",
    h "466dcc942660d1ca2e19ba92e9de39c98146f6ba",
    h "f7ab3789d99b828df1bdb889d350ac34d259f93d",
    h "5e1c4380e14b2522a7351cbbc5c52a9d5f8256ef",
    h "49d22e3e6c1429eeec79b6e3035ae43439c0faff",
    h "267705f372fec61e62941c74e65678ac415063c5",
    h "43c059a0c58f5422a977a13428b70b85528e97f9",
    h "700d70f83922e60eb5d43a62161631a3ffc44849",
    h "54702771fc165eada1c3d22af07524b4ff966891",
    h "44a23df9e810f72d7c1cd1a471b631663963679c",
    h "94b4232bbb181c891d35ea0be01dc973d7f27a32",
    h "843f04998635a57dc1a0faf15ce9f8524e228fb9",
    h "5cbe3131645f1d16ba73ac2704323406f2936487",
    h "dd63e6702f0b1f5570c6b8500bc2a9228e573be3",
    h "ccd0c4d79b5d0977902b21d4433055d878e3689a",
    h "63686981e0dc25f79aa1a1e4957e1b3ffc60c106",
    h "ef036c2fb11e0bc06abc42f16b3e9ef05d6c1417",
    h "49bae0544ad1f351bd4818416963d88ecb79d497",
    h "cfccd636424a29a4d41cfac23e16f0f21f080af1",
    h "dd2b06adf7b0f96f27f6e28deb510cd134427e3d",
    h "693264d6aa3b7fba0b36ad25a6dc3db86bb2c2de",
    h "efd6e4659c73c2275d0a4c37427b65244d9227b5",
    h "f11ffe2ff24474689558770c0d110ca2de5349bd",
    h "ac250dc0277f1602a0e09fd43f451ffa1f49af1f",
    h "665d087290bf97adc23ce5f871fd95912cb843ac",
    h "101e93a276f2c7c9fb3f205cfb322d803851d209",
    h "5712288ca2d86999182059eed2689d7121301ff3",
    h "b4f7848ea035ed7aceb3550001c9f385b1d6b497",
    h "93615f32760fa704711705b0c36528351174167d",
    h "6b14419ebf916d7615a109dfc3294dfd579263ac",
    h "47929d45bb4cfdb5346194381c7e6d0f9bd2e555",
    h "2321bc709ee3ce5f5352de74967206c5153ef139"]
  ngroups := 3
  evs := [.grp 0 4 [7, 1, 0], .look 0 2 0, .look 0 1 1, .grp 1 2 [6, 2], .look 1 1 2, .grp 2 4 [5, 4, 3], .look 2 2 3, .look 2 1 4, .look 2 0 5, .look 1 0 6, .look 0 0 7, .free 8]
  gates := [⟨false, 57⟩, ⟨false, 59⟩, ⟨false, 59⟩, ⟨false, 59⟩, ⟨false, 59⟩, ⟨false, 59⟩, ⟨false, 59⟩, ⟨false, 59⟩, ⟨false, 59⟩]
  fresh := h "02e592eb9039c232e2f304877fc10709e83258378e9f82ce8b40abca79222c48f7"

/-- The bytes of the script, as `ilock.script_of` builds them. -/
def script : Bytes := h "14f5fce22bd255e7453e249ff66a5d014f1ed4efd014e2a9942ff8a5162a91bca6d5feb18dd68b8ef9e814885684783fae9bdf0a93e4ee5cd44d9344864eb214dfb8067659a6fd0615afb5a8b8596fadff4e0b6e143a95a832c30e4439a1dc22477b1e7e6eaf30dfdd14b0b8e6f79a228d09820ac54f61586fe39c9e5cfe14af97154feede31faf0a7265dd3dea8f03bc1e15e14bc3e1408d99f05c520e34a154d4033626dc6685114a8c476ed88a8ab6a21a1eb901464b81ddba6a7e91418e11f92905209aaffe064acd586f3ed258c3d151474f568a41b0d5fce4156c55817b8cef4aae84ff8143aa49e3b40fff8d48278105e5debf307ec9f72bc1418b478f21db01c3d2bfaddac770a933349ed20d21441b6dd6ce751f180ab917d925a1c0b62e3b0c937149d9fed067fb60ffea8d836357192af0cdf1f17141444bb14860195f594a03354dc2f20258a3324ce2a14c3f2115e5d9fa438e01f51bd3e37f3fb2a58b3f9143285ce80b2ee16a524a6ed037fc6bdfd825a4966143d67689f6113b9fdedd172f6ea5eb7790ee24c3814020ac8b4a65650ba910aa15bc36874769d4e7159141fda7b3e3a8b6bedb68c199ca31a62534e28ebf0148bf89aa2b5c6c6861f19aeb2ed9ddfe621f717e414169045247665d2c1c8b4506a60b810e91948e86c14ecf67c019c6c59eeb2357c9096c51020107115fc142392fdbf54ff16c6dd760994d99da27642de8fd014628873978035919eb45bcb9028ecfe839d757ac1142abf8373d56ea550b7a3a161e60366bfa5a6e8f414d58efd8692a7330913fab989bbead73836b52a541481667faf4e1c35a27d70e007ae9c74c862e49b7e14e07c4128aba82e36497eb582c06838130b70b07b14bf6bcd4b68d9eda784cd771655f14d0270f4cecd14fa63cbd0c3e3ad3fc71ba4868a3cb113473d889414e5bdd0ee6f4714f23c3f8e2ac4533bb859c3680e14699e8d83341b2a9ec8380372bea66247205b4e18144e1dc4e8f4759dbcb032e66b01752c15eff71bdd14521833e7874b946479153b5539141d48dc0b81221415acd23ee595433116698941ede6f44d2367c2781431c902c8367baa0e96c4a760be9e6757fb9af40b14a0fce2288d0da18e8c88313b3bb84138a5f4c3c1144decc25da30549176d5418bd43fcd3fb318b2db8146867d50ecc11e884c10e61fd9843af3d274c3ed91489eb6768765b2a08c00f0bd95c0a2ae9eaf3702914c6ea2acb1d897d506952ccbed61b6c18c6fed309149ef61c8159a64e175f285601911a1342206857e414b37e125fa63a8c236146037dde3a9b81310801ae14b4c3da562f6be249a24662a3861d26f32fbd48ed14295f765dd12c1c0f672847e40d84c36f380ee39d149604fdaf1b01b990300a1b7764763fccf1931ff11427e1a888f8ffab92c4f5b66fa46fda2e06b22d3f14925bfd60e22768c5b9b6033b5a778ad04e2d184814c8f33fd5474f483d4acecd3a43a05029519a248514466dcc942660d1ca2e19ba92e9de39c98146f6ba14f7ab3789d99b828df1bdb889d350ac34d259f93d145e1c4380e14b2522a7351cbbc5c52a9d5f8256ef1449d22e3e6c1429eeec79b6e3035ae43439c0faff14267705f372fec61e62941c74e65678ac415063c51443c059a0c58f5422a977a13428b70b85528e97f914700d70f83922e60eb5d43a62161631a3ffc448491454702771fc165eada1c3d22af07524b4ff9668911444a23df9e810f72d7c1cd1a471b631663963679c1494b4232bbb181c891d35ea0be01dc973d7f27a3214843f04998635a57dc1a0faf15ce9f8524e228fb9145cbe3131645f1d16ba73ac2704323406f293648714dd63e6702f0b1f5570c6b8500bc2a9228e573be314ccd0c4d79b5d0977902b21d4433055d878e3689a1463686981e0dc25f79aa1a1e4957e1b3ffc60c10614ef036c2fb11e0bc06abc42f16b3e9ef05d6c14171449bae0544ad1f351bd4818416963d88ecb79d49714cfccd636424a29a4d41cfac23e16f0f21f080af114dd2b06adf7b0f96f27f6e28deb510cd134427e3d14693264d6aa3b7fba0b36ad25a6dc3db86bb2c2de14efd6e4659c73c2275d0a4c37427b65244d9227b514f11ffe2ff24474689558770c0d110ca2de5349bd14ac250dc0277f1602a0e09fd43f451ffa1f49af1f14665d087290bf97adc23ce5f871fd95912cb843ac14101e93a276f2c7c9fb3f205cfb322d803851d209145712288ca2d86999182059eed2689d7121301ff314b4f7848ea035ed7aceb3550001c9f385b1d6b4971493615f32760fa704711705b0c36528351174167d146b14419ebf916d7615a109dfc3294dfd579263ac1447929d45bb4cfdb5346194381c7e6d0f9bd2e555142321bc709ee3ce5f5352de74967206c5153ef13901757a01587a01547a6f94947a0281007aa6887a015479a9887a015679a988016c7a01597a6e94907a017b7aa6887a015979a98801657a01617a015d7a6f94947a01777aa6887a015d79a9887a015f79a9887a016179a9887a016379a9887a016579a98801677a7a016879a9886d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d785379ad53798201398878adabadad785379ad537982013b8878adabadad785379ad537982013b8878adabadad785379ad537982013b8878adabadad785379ad537982013b8878adabadad785379ad537982013b8878adabadad785379ad537982013b8878adabadad785379ad537982013b8878adabadad785379ad537982013b8878adabadad2102e592eb9039c232e2f304877fc10709e83258378e9f82ce8b40abca79222c48f7ac"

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

end TagFirstLevel72

end Gate
