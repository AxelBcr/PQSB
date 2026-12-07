/-
TagFirstNear85: the candidate with tags over groups, checked first, interleaved, given as its bytes. Written by
`gate-proof/check/tagfirst_instance.py` from the builder; do not edit by hand.

The row near85 of `research/tagfirst/levels/near.json` on the branch `tagfirst-levels` of
veilgets/test-pqsb-stuff (the lock nearest the shipped level 85), with the published spend leaving at most 4 arrangements.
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

namespace TagFirstNear85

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
    h "e1f12fb165cfbb5532b08435ad5e27c5d9124f10",
    h "f42bf05055f2b830de6e7e8e62ffc4ce5aafcedf",
    h "c42352e805313dfba874460c59c71662d97acde7",
    h "e53b465572cf757f3e970af6a2e33371afba4113",
    h "309746c955c5c84cd1ca6a99f6613609d04a9433",
    h "3eb5afef8c1c86862c90d68f79e16fe09a6a78c1",
    h "d07b562cf5053aed1263f6c09a8b95ac2b829121",
    h "0db132d209d40fae299f1177ee7361f6f96e9eaa",
    h "872f4fe3dcfaabd97c6567a6d6a18c7f2a809af0",
    h "f2c738ac3b5175f3531d2b5d0b83600f71095073",
    h "e67230425d92868238d9cef0438a287105f96f4a",
    h "fdede4d106770e3d33227669a5db273454e68928",
    h "7c2aa6fc96e82d66995fcb590a3f1b167783ddf0",
    h "1de74210def8795899f6ec82794f41dca2983936",
    h "f9082fb4dca9c7326f5feda6a9b6a97a311b0c7d",
    h "8a996e96f26d7adce0191e9af68175161b66402e",
    h "1e584d7eb00f4a90b92863cccf79d03b95470f67",
    h "4816c31e81ace7332b6038d1660df2d932880fff",
    h "cab21a2ff6c2ca51f3235dda9d64ce4b27948172",
    h "3a6c2cbc6b1a8ab5ce86d8d14fa235acfd33edc7",
    h "060f533b88767c90e12d796f0c582fd08294af69",
    h "bf3a7b2bbe6b9bf3f271c22753afcec5b4401672",
    h "3de8181fa32d8066021a54480cc8fd6c6f51b8c7",
    h "6090e8ef453faad11d372c9e8fa5ff954c1d71d0",
    h "9a6fad31b8a5a50d66fe263df01f18545e15dfbe",
    h "35632be7a5d6f8c16bdfeeff293c80abe3ee3483",
    h "b099fcf00d30476d3d7cec108ab8e39086cc4140",
    h "0c9c320d8fde24d292cffb39c6740842eaec21f9",
    h "233edf12053a32085cc8147641ad529383535a1f",
    h "2497c1cdf5f55d5e060d8225a09b5684e45ca0be",
    h "a6782e78eb15debb6088dd5a2ff371e4d0a224b4",
    h "1614e22aa0430b89913f32c8484d748d2c84f8dd",
    h "c3a28c137dbad3cee9cb1d9e4c7cb055a6cb4e87",
    h "d436810641b1254e207492dccffe42748143b5e6",
    h "7c513ddb8f9c2c1500b117c7494a6631b9a85c1d",
    h "379cbb612e2e9080dce69d6f9f68f3a2ad613063",
    h "3bb315ce03c75ab32fc65fc7c574c2fd9d576b37",
    h "921cfdebf43f87a8239cd7142ab43efc5346aa6f",
    h "3263ed777f019591bfb7376c3308c925a1a8867c",
    h "ee765a109bf15da4edfdc8a87a3aadbc4b7c9a28",
    h "66cd90fbec65d2a9c856f0209f93c1979e94818f",
    h "e254e707bc65b7abed7ea42365599bea42a9db7a",
    h "3d7c6954622c5a646095c19909895afbaa054938",
    h "7ea80e72dcffc08a00f0a20e869da6800dec1406",
    h "6d86d5604f2d6de0da9641108987fe4afbfe8ae6",
    h "dca591e5443bdd9a79b93966b38f8986657b1ebb",
    h "f8155baa8468c8d5a6c04a532f56ccdfd6ccca30",
    h "c8389404126acca7ed7bf1098fcb2892b0e9a5c2",
    h "c051334743b241fb101577b9b3c8210215304ccd",
    h "b7707166d3da0bf367a9388ceaa6d97264da4cd1",
    h "1ff9589f7510fddc5a2d874b9cf52a8b17eee54d",
    h "5504c8be693b58cde4f1367bd2db2f4c8c1ac45d",
    h "cfc100139d3f160cc79f14c448b45a070e376870",
    h "f129fa04fbbe3cfcfef9aec48c09b6e513186e29",
    h "6ff3576951119808b4165821d49a15beaa9a7516",
    h "93b2757eab0cc3e7d11d2abc8ff9dbdfa193f6f7",
    h "5c415f70fafa77c27bb1ab1b3a4dbc1f360d6e4d",
    h "431457a37c1a4d8da926fc22355f38ca47c54243",
    h "6df4ed98e4dc24465bcf5a342a2b3edd9ec0ba4e",
    h "64052fb1a5003a21141540656473ade5ccc63261",
    h "5b29d34fbf274a5dacaa53b658486f538a9ab9ff",
    h "9ed27206ba45c79e05a6974d49522ebed9859d27",
    h "03bc1cf3c5b5a4f91e647556141e9b6593977c28",
    h "fa469888f90252bc12590141ef2282cdca22fc50",
    h "be64fd51f1022f660573b3ee3b5d763598c04e33",
    h "e57db56e260865e5e2521e476da9e518d9fefbc8",
    h "9b1f0beb9ddb70e1dd2c15c228894c0b6027dd9c",
    h "6632b57608a24a6dde485d699d856be845da46d1",
    h "6672a7ec48b0a3845e63c729b29af5cb872a04ea",
    h "1c8d9f86ec153c0a627cffb4e8446ddbb511633c",
    h "c82472a8fd27f1f467e1927ce656c243634668c5",
    h "c77aa0b9147cf9371ad3cd2768598bcdfffc361d",
    h "56b9c5f3a0ad317005b533624d7ddfddc3eede9d",
    h "b8154cb9cf91a3923f55e07009d849f8993a4d6d",
    h "2078d6c9fcb63653f0963e445f091a2b0cfc193f",
    h "56927a980fcd297cd8ab6d350e2e7c4fad567d4d",
    h "a7313cddff60f8d8436407ba8be14317bf1c5110",
    h "75bf95a982de6f424825e59da6c9e5e0e5622594",
    h "a8b0393c0c847dd023ddcf43ca25506e2909e6c0",
    h "22aa79b338ac446a289562e3048702980d4d2b50",
    h "388b54508e34174906fef1ea1df48df43fb33f37",
    h "35875e3de529bfd7cb32501010840d1ce5d3da6b"]
  ngroups := 3
  evs := [.grp 0 4 [7, 1, 0], .look 0 2 0, .look 0 1 1, .grp 1 2 [6, 2], .look 1 1 2, .grp 2 4 [5, 4, 3], .look 2 2 3, .look 2 1 4, .look 2 0 5, .look 1 0 6, .look 0 0 7, .free 8]
  gates := [⟨false, 56⟩, ⟨false, 59⟩, ⟨false, 59⟩, ⟨false, 59⟩, ⟨false, 59⟩, ⟨false, 59⟩, ⟨false, 59⟩, ⟨false, 59⟩, ⟨false, 59⟩]
  fresh := h "034e2273fb7d70ccc2674f15b3d6daf9b024af76d6ed949f6cfb2c34619f900e27"

/-- The bytes of the script, as `ilock.script_of` builds them. -/
def script : Bytes := h "14e1f12fb165cfbb5532b08435ad5e27c5d9124f1014f42bf05055f2b830de6e7e8e62ffc4ce5aafcedf14c42352e805313dfba874460c59c71662d97acde714e53b465572cf757f3e970af6a2e33371afba411314309746c955c5c84cd1ca6a99f6613609d04a9433143eb5afef8c1c86862c90d68f79e16fe09a6a78c114d07b562cf5053aed1263f6c09a8b95ac2b829121140db132d209d40fae299f1177ee7361f6f96e9eaa14872f4fe3dcfaabd97c6567a6d6a18c7f2a809af014f2c738ac3b5175f3531d2b5d0b83600f7109507314e67230425d92868238d9cef0438a287105f96f4a14fdede4d106770e3d33227669a5db273454e68928147c2aa6fc96e82d66995fcb590a3f1b167783ddf0141de74210def8795899f6ec82794f41dca298393614f9082fb4dca9c7326f5feda6a9b6a97a311b0c7d148a996e96f26d7adce0191e9af68175161b66402e141e584d7eb00f4a90b92863cccf79d03b95470f67144816c31e81ace7332b6038d1660df2d932880fff14cab21a2ff6c2ca51f3235dda9d64ce4b27948172143a6c2cbc6b1a8ab5ce86d8d14fa235acfd33edc714060f533b88767c90e12d796f0c582fd08294af6914bf3a7b2bbe6b9bf3f271c22753afcec5b4401672143de8181fa32d8066021a54480cc8fd6c6f51b8c7146090e8ef453faad11d372c9e8fa5ff954c1d71d0149a6fad31b8a5a50d66fe263df01f18545e15dfbe1435632be7a5d6f8c16bdfeeff293c80abe3ee348314b099fcf00d30476d3d7cec108ab8e39086cc4140140c9c320d8fde24d292cffb39c6740842eaec21f914233edf12053a32085cc8147641ad529383535a1f142497c1cdf5f55d5e060d8225a09b5684e45ca0be14a6782e78eb15debb6088dd5a2ff371e4d0a224b4141614e22aa0430b89913f32c8484d748d2c84f8dd14c3a28c137dbad3cee9cb1d9e4c7cb055a6cb4e8714d436810641b1254e207492dccffe42748143b5e6147c513ddb8f9c2c1500b117c7494a6631b9a85c1d14379cbb612e2e9080dce69d6f9f68f3a2ad613063143bb315ce03c75ab32fc65fc7c574c2fd9d576b3714921cfdebf43f87a8239cd7142ab43efc5346aa6f143263ed777f019591bfb7376c3308c925a1a8867c14ee765a109bf15da4edfdc8a87a3aadbc4b7c9a281466cd90fbec65d2a9c856f0209f93c1979e94818f14e254e707bc65b7abed7ea42365599bea42a9db7a143d7c6954622c5a646095c19909895afbaa054938147ea80e72dcffc08a00f0a20e869da6800dec1406146d86d5604f2d6de0da9641108987fe4afbfe8ae614dca591e5443bdd9a79b93966b38f8986657b1ebb14f8155baa8468c8d5a6c04a532f56ccdfd6ccca3014c8389404126acca7ed7bf1098fcb2892b0e9a5c214c051334743b241fb101577b9b3c8210215304ccd14b7707166d3da0bf367a9388ceaa6d97264da4cd1141ff9589f7510fddc5a2d874b9cf52a8b17eee54d145504c8be693b58cde4f1367bd2db2f4c8c1ac45d14cfc100139d3f160cc79f14c448b45a070e37687014f129fa04fbbe3cfcfef9aec48c09b6e513186e29146ff3576951119808b4165821d49a15beaa9a75161493b2757eab0cc3e7d11d2abc8ff9dbdfa193f6f7145c415f70fafa77c27bb1ab1b3a4dbc1f360d6e4d14431457a37c1a4d8da926fc22355f38ca47c54243146df4ed98e4dc24465bcf5a342a2b3edd9ec0ba4e1464052fb1a5003a21141540656473ade5ccc63261145b29d34fbf274a5dacaa53b658486f538a9ab9ff149ed27206ba45c79e05a6974d49522ebed9859d271403bc1cf3c5b5a4f91e647556141e9b6593977c2814fa469888f90252bc12590141ef2282cdca22fc5014be64fd51f1022f660573b3ee3b5d763598c04e3314e57db56e260865e5e2521e476da9e518d9fefbc8149b1f0beb9ddb70e1dd2c15c228894c0b6027dd9c146632b57608a24a6dde485d699d856be845da46d1146672a7ec48b0a3845e63c729b29af5cb872a04ea141c8d9f86ec153c0a627cffb4e8446ddbb511633c14c82472a8fd27f1f467e1927ce656c243634668c514c77aa0b9147cf9371ad3cd2768598bcdfffc361d1456b9c5f3a0ad317005b533624d7ddfddc3eede9d14b8154cb9cf91a3923f55e07009d849f8993a4d6d142078d6c9fcb63653f0963e445f091a2b0cfc193f1456927a980fcd297cd8ab6d350e2e7c4fad567d4d14a7313cddff60f8d8436407ba8be14317bf1c51101475bf95a982de6f424825e59da6c9e5e0e562259414a8b0393c0c847dd023ddcf43ca25506e2909e6c01422aa79b338ac446a289562e3048702980d4d2b5014388b54508e34174906fef1ea1df48df43fb33f371435875e3de529bfd7cb32501010840d1ce5d3da6b01757a01587a01547a6f94947a0281007aa6887a015479a9887a015679a988016c7a01597a6e94907a017b7aa6887a015979a98801657a01617a015d7a6f94947a01777aa6887a015d79a9887a015f79a9887a016179a9887a016379a9887a016579a98801677a7a016879a9886d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d785379ad53798201388878adabadad785379ad537982013b8878adabadad785379ad537982013b8878adabadad785379ad537982013b8878adabadad785379ad537982013b8878adabadad785379ad537982013b8878adabadad785379ad537982013b8878adabadad785379ad537982013b8878adabadad785379ad537982013b8878adabadad21034e2273fb7d70ccc2674f15b3d6daf9b024af76d6ed949f6cfb2c34619f900e27ac"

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

end TagFirstNear85

end Gate
