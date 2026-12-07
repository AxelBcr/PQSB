/-
TagFirstLevel88: the candidate with tags over groups, checked first, interleaved, given as its bytes. Written by
`gate-proof/check/tagfirst_instance.py` from the builder; do not edit by hand.

The row of target 88 of `research/tagfirst/levels/levels.json` on the branch `tagfirst-levels` of
veilgets/test-pqsb-stuff, with the published spend leaving at most 6 arrangements.
Built by `ilock.script_of` through `irun.ILock` (research/tagfirst/ilock.py of commit 33dbd7b with this repository's qsb2, the files of tagfirst-import (5de2bce), read from pqai-btc-everything/implementation-app) from the public test label 'tagfirst check'.
Its secrets follow from that label: a test lock, never to be funded.

2,036 bytes, schedule `AllBlClllllf` with joins `424`, 9 positions that ask [55, 59, 59, 59, 59, 59, 59, 59, 59] bytes,
82 commitments, 3 groups. The events are those of `ilock.events`.

`bytes_eq` and `parse_eq` are checked by Lean's kernel, which runs the model's script and the parser of
`TagFirstBytes.lean` on these bytes (`decide +kernel`, no axiom). `ok` is what `tlock_sound` asks of the schedule,
also by the kernel. `sound` is `tag_bytes_chain` for them.
-/
import GateProof.TagFirstCases

namespace Gate

namespace TagFirstLevel88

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
    h "3f1528b4f60079960e6fd4f5ffa42f77b73cd6e7",
    h "b7fab1a57a47a65487c8be1067a5f627a1e5a013",
    h "5224d344d096feeb044d06f76c5703b265f7b909",
    h "3345f03213e2e23bbd8988256f2e268acc380272",
    h "0a5b835758f4c861443f83f8c7bbed141bf93763",
    h "4c312014fdf41afe49926e90cbb2316944f7dc2e",
    h "4091a1be8f54babe9126e23c1af1d2753df735ac",
    h "4e0925c60e36b222a360b31cf1a11438b943301b",
    h "1cd186795774a32a81cfb7328a7a7ecee1c1f537",
    h "e69657da4da90fd616a85e5b177f817037ce1aa7",
    h "e104ea82b065fbd68f6d04084a13d45f901fe7df",
    h "40257cf77d2422c0e757c9ac2daea5f48f2b4d4a",
    h "60bf44be42d177c81965b5d8a7329240fd1d84b7",
    h "ed88ad6a4f8e924a196423fc718e99e5d7fe4d23",
    h "4303aaafcb6f1dc155c582e4a6f95808a9a5a383",
    h "683f6b92131839c2cd19db25261742764285965c",
    h "53258e02452ff77f4c9e6dfe19fe82786c2d9e0b",
    h "b293a28d9696718c861defb22816971579ed33f4",
    h "9c0734715c55d724b894d7948554a72e0b0b064b",
    h "847ec7cce4718b586803699256ff0641753b6722",
    h "036fedbd8624ea29ac3492bd17c317323c6760ce",
    h "ec03ed778e0ebf2379058998365adfb67317766a",
    h "02ff08b603b4a771614cc0340f61cb5196880cd5",
    h "9de9066569dec61048fa46b17c3f72dd8a6713eb",
    h "0646e82ae48fe773904688c62c505714dd2fc1cb",
    h "fd6163b451d281e6b49f38aa0afad2bfe0c68daf",
    h "f8e7774c4a61e7edcfffc7210217baba6cc31fef",
    h "6a8a8a2a1a9580dc2243432a2fa5cfddfb961d3e",
    h "56da710bb38c7b1fcc7cdfb43a7946f84ccfdc41",
    h "cf92037ae5d250f4a1c07f01a39915d610078624",
    h "43792db73b78aafc70c89927e61dbfcd044133b1",
    h "381b61e6f6330058271d448e5ef58db812857c94",
    h "fdd14024add3f415ac8cc94202f656cd5693fcd8",
    h "f3b45230899bea71d4ffee966136c581ad74d9b9",
    h "933325657dbbb86065f6e54bdefeabfa9d2c4397",
    h "ab178efb3b22df87f77777ba0d066f7cb4a3789b",
    h "ddd328fb684a0c4a62a7ef3ed42fe9caf321110f",
    h "5b90b602763ab6811f965d00779e891e42449d71",
    h "bbfdc053557383001c134dedbfc772d4663b1e41",
    h "660f6c5af8791979fcc9987327c481532bb44002",
    h "9deeb72777d0b598932f38be2075ebee63c48780",
    h "e00647f4dd268759ac56fa74d04e8e1beb2e1719",
    h "66bd8a8de8d5057d31c18afe25f5879040c4b284",
    h "cd76b0ea18c454c151cf5ac30ef4db2dae69d630",
    h "22c6bb22cefabc351f72423dfac53770b486c465",
    h "b0435e1264dd45ca85681a9ad617ff452a3ceed9",
    h "ad5ec899f54012246a4d86522718c55270959615",
    h "75e8f1b1c85913cd3c0cfd9628ef1f95363e2331",
    h "6f8242c5f4aafe8011e4ee92b538aa359e59a5d7",
    h "5caa31ae763a2d9aef5aa144bbd3ffbd391ed521",
    h "8a117217fc2fa8e3e3e9fb74dfacd7c4374b1b6d",
    h "9eb6b4320698855cb78221aa8eab684d67130426",
    h "36ab3ad7a0292cf3104b8bf6d620a0bc1763160f",
    h "254efe8cdc04adf5f6bfe1e7b8d0942e5a7d2516",
    h "a8169a7e4f7ff412fe74f27d1c8bbe65e1088438",
    h "c49a0f3834f55b32c238e6c814d064107f8d6b10",
    h "f552b32011cf5e7b73848f94caa5254081dc0f42",
    h "ae8929402ebe8107ec8605731e872920e0b85a4a",
    h "4e236b8267c721209bfc4b7821bd1b7e71c2cae9",
    h "f429a6682b60bf5c99fca5fd7343f3984acde7d6",
    h "34fbf59ae4738aeb95e8374ad5dd6a8ee8caa8c7",
    h "57c4400e0187df20eaaec5d73eb38d65747caa39",
    h "772398aff9da1312f49b01a31e924ea7acdde207",
    h "b04cd0384b8042cdf89ad5caf52493edcc1979ac",
    h "f10f59535d005cab867dcaea07bcc6b746ddf168",
    h "ac8759cf677172424522d5e10834cf12ae200e3d",
    h "3197f058173190ea5bde1e613c28cb9b08282a09",
    h "5382da8166637a1f7ab53c4c442d32185ba11051",
    h "5b6d92f226cc8383faefa48259aed81ea96fb53f",
    h "a9f7ea7a00a00b46d098f7b844861fbb2dc22464",
    h "0740511b6d7de9639353fcaca282d49896145309",
    h "fc5db184efb7df67c54c39715c83a8b1a10d1a17",
    h "c9e5a18139feb97d278d246ed6e32da0d41e5085",
    h "8f9cfa9e96734e3ece69cc1585c02f5f29c5b6e4",
    h "879af09e4e167eceaa381748f8ba382b3d8f2e8f",
    h "092e1e6a37fa4002c74ea28006e93788265ef4ca",
    h "7fa772fc366c78e51dfaa8c37cd5933adca52ef7",
    h "0977b508c6326e260c1668a593d7e282577f0f37",
    h "9f4a3812bba4540fe3ab31e35e5e0be4cd106a77",
    h "ea8594d48709cd39b8ee9144e3b772f1440f2311",
    h "ed0e0a0b3c5ba17797bf0fc3f48b75760e99c849",
    h "d7f973005c974433ed0e4e8544893b4efbf8bae6"]
  ngroups := 3
  evs := [.grp 0 4 [7, 1, 0], .look 0 2 0, .look 0 1 1, .grp 1 2 [6, 2], .look 1 1 2, .grp 2 4 [5, 4, 3], .look 2 2 3, .look 2 1 4, .look 2 0 5, .look 1 0 6, .look 0 0 7, .free 8]
  gates := [⟨false, 55⟩, ⟨false, 59⟩, ⟨false, 59⟩, ⟨false, 59⟩, ⟨false, 59⟩, ⟨false, 59⟩, ⟨false, 59⟩, ⟨false, 59⟩, ⟨false, 59⟩]
  fresh := h "03e9b116fe234d300a9581ebbfa0fd19094fcc52013765fe196c600edbafa36b9c"

/-- The bytes of the script, as `ilock.script_of` builds them. -/
def script : Bytes := h "143f1528b4f60079960e6fd4f5ffa42f77b73cd6e714b7fab1a57a47a65487c8be1067a5f627a1e5a013145224d344d096feeb044d06f76c5703b265f7b909143345f03213e2e23bbd8988256f2e268acc380272140a5b835758f4c861443f83f8c7bbed141bf93763144c312014fdf41afe49926e90cbb2316944f7dc2e144091a1be8f54babe9126e23c1af1d2753df735ac144e0925c60e36b222a360b31cf1a11438b943301b141cd186795774a32a81cfb7328a7a7ecee1c1f53714e69657da4da90fd616a85e5b177f817037ce1aa714e104ea82b065fbd68f6d04084a13d45f901fe7df1440257cf77d2422c0e757c9ac2daea5f48f2b4d4a1460bf44be42d177c81965b5d8a7329240fd1d84b714ed88ad6a4f8e924a196423fc718e99e5d7fe4d23144303aaafcb6f1dc155c582e4a6f95808a9a5a38314683f6b92131839c2cd19db25261742764285965c1453258e02452ff77f4c9e6dfe19fe82786c2d9e0b14b293a28d9696718c861defb22816971579ed33f4149c0734715c55d724b894d7948554a72e0b0b064b14847ec7cce4718b586803699256ff0641753b672214036fedbd8624ea29ac3492bd17c317323c6760ce14ec03ed778e0ebf2379058998365adfb67317766a1402ff08b603b4a771614cc0340f61cb5196880cd5149de9066569dec61048fa46b17c3f72dd8a6713eb140646e82ae48fe773904688c62c505714dd2fc1cb14fd6163b451d281e6b49f38aa0afad2bfe0c68daf14f8e7774c4a61e7edcfffc7210217baba6cc31fef146a8a8a2a1a9580dc2243432a2fa5cfddfb961d3e1456da710bb38c7b1fcc7cdfb43a7946f84ccfdc4114cf92037ae5d250f4a1c07f01a39915d6100786241443792db73b78aafc70c89927e61dbfcd044133b114381b61e6f6330058271d448e5ef58db812857c9414fdd14024add3f415ac8cc94202f656cd5693fcd814f3b45230899bea71d4ffee966136c581ad74d9b914933325657dbbb86065f6e54bdefeabfa9d2c439714ab178efb3b22df87f77777ba0d066f7cb4a3789b14ddd328fb684a0c4a62a7ef3ed42fe9caf321110f145b90b602763ab6811f965d00779e891e42449d7114bbfdc053557383001c134dedbfc772d4663b1e4114660f6c5af8791979fcc9987327c481532bb44002149deeb72777d0b598932f38be2075ebee63c4878014e00647f4dd268759ac56fa74d04e8e1beb2e17191466bd8a8de8d5057d31c18afe25f5879040c4b28414cd76b0ea18c454c151cf5ac30ef4db2dae69d6301422c6bb22cefabc351f72423dfac53770b486c46514b0435e1264dd45ca85681a9ad617ff452a3ceed914ad5ec899f54012246a4d86522718c552709596151475e8f1b1c85913cd3c0cfd9628ef1f95363e2331146f8242c5f4aafe8011e4ee92b538aa359e59a5d7145caa31ae763a2d9aef5aa144bbd3ffbd391ed521148a117217fc2fa8e3e3e9fb74dfacd7c4374b1b6d149eb6b4320698855cb78221aa8eab684d671304261436ab3ad7a0292cf3104b8bf6d620a0bc1763160f14254efe8cdc04adf5f6bfe1e7b8d0942e5a7d251614a8169a7e4f7ff412fe74f27d1c8bbe65e108843814c49a0f3834f55b32c238e6c814d064107f8d6b1014f552b32011cf5e7b73848f94caa5254081dc0f4214ae8929402ebe8107ec8605731e872920e0b85a4a144e236b8267c721209bfc4b7821bd1b7e71c2cae914f429a6682b60bf5c99fca5fd7343f3984acde7d61434fbf59ae4738aeb95e8374ad5dd6a8ee8caa8c71457c4400e0187df20eaaec5d73eb38d65747caa3914772398aff9da1312f49b01a31e924ea7acdde20714b04cd0384b8042cdf89ad5caf52493edcc1979ac14f10f59535d005cab867dcaea07bcc6b746ddf16814ac8759cf677172424522d5e10834cf12ae200e3d143197f058173190ea5bde1e613c28cb9b08282a09145382da8166637a1f7ab53c4c442d32185ba11051145b6d92f226cc8383faefa48259aed81ea96fb53f14a9f7ea7a00a00b46d098f7b844861fbb2dc22464140740511b6d7de9639353fcaca282d4989614530914fc5db184efb7df67c54c39715c83a8b1a10d1a1714c9e5a18139feb97d278d246ed6e32da0d41e5085148f9cfa9e96734e3ece69cc1585c02f5f29c5b6e414879af09e4e167eceaa381748f8ba382b3d8f2e8f14092e1e6a37fa4002c74ea28006e93788265ef4ca147fa772fc366c78e51dfaa8c37cd5933adca52ef7140977b508c6326e260c1668a593d7e282577f0f37149f4a3812bba4540fe3ab31e35e5e0be4cd106a7714ea8594d48709cd39b8ee9144e3b772f1440f231114ed0e0a0b3c5ba17797bf0fc3f48b75760e99c84914d7f973005c974433ed0e4e8544893b4efbf8bae601757a01587a01547a6f94947a0281007aa6887a015479a9887a015679a988016c7a01597a6e94907a017b7aa6887a015979a98801657a01617a015d7a6f94947a01777aa6887a015d79a9887a015f79a9887a016179a9887a016379a9887a016579a98801677a7a016879a9886d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d785379ad53798201378878adabadad785379ad537982013b8878adabadad785379ad537982013b8878adabadad785379ad537982013b8878adabadad785379ad537982013b8878adabadad785379ad537982013b8878adabadad785379ad537982013b8878adabadad785379ad537982013b8878adabadad785379ad537982013b8878adabadad2103e9b116fe234d300a9581ebbfa0fd19094fcc52013765fe196c600edbafa36b9cac"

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

end TagFirstLevel88

end Gate
