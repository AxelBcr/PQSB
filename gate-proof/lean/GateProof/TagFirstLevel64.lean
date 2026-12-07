/-
TagFirstLevel64: the candidate with tags over groups, checked first, interleaved, given as its bytes. Written by
`gate-proof/check/tagfirst_instance.py` from the builder; do not edit by hand.

The row of target 64 of `research/tagfirst/levels/levels.json` on the branch `tagfirst-levels` of
veilgets/test-pqsb-stuff, with the published spend leaving at most 6 arrangements.
Built by `ilock.script_of` through `irun.ILock` (research/tagfirst/ilock.py of commit 33dbd7b with this repository's qsb2, the files of tagfirst-import (5de2bce), read from pqai-btc-everything/implementation-app) from the public test label 'tagfirst check'.
Its secrets follow from that label: a test lock, never to be funded.

2,036 bytes, schedule `AllBlClllllf` with joins `424`, 9 positions that ask [58, 59, 59, 59, 59, 59, 59, 59, 59] bytes,
82 commitments, 3 groups. The events are those of `ilock.events`.

`bytes_eq` and `parse_eq` are checked by Lean's kernel, which runs the model's script and the parser of
`TagFirstBytes.lean` on these bytes (`decide +kernel`, no axiom). `ok` is what `tlock_sound` asks of the schedule,
also by the kernel. `sound` is `tag_bytes_chain` for them.
-/
import GateProof.TagFirstCases

namespace Gate

namespace TagFirstLevel64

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
    h "a02363e0a884e4afe816b10da0f42208a812cc01",
    h "0b32c75fded218a2bbe23cd9962911a3acb749ea",
    h "c1fbaa31183ec16ec83058b9e59bf8d648052cc4",
    h "d28822f08c79404e6ab846c9b71010b841c0b3ed",
    h "64d045c855b0490a2dae59b0bb969aa6feed0d8e",
    h "febd1369e88253b65f94465574f4e3b04b80c74c",
    h "6fdad15ea211e7cb416ab423d339feb859274ecd",
    h "312f60ab0062aea08e19d1b7dbc6ff3ce11b9777",
    h "7481c8125002695b569462d5d567daa7ae3dd7ac",
    h "c859fa257cc03893ab65d36cabebe6de947287e7",
    h "b2db3fb94a41e4cf78f8d22c581a7ff8fe7e77bd",
    h "a0401d373895732fba74fbb0437ec5c9c2128e54",
    h "8fad456e88ef1a9b90e8760d84eadb932ac6d8e0",
    h "6ca7780ecfeb5b6bd9331321d8243cd9b90ad1c2",
    h "11455b4f3bd6d46473678c9997ccc40cf24894ad",
    h "b0ae5fde05a16c3d4dbf36ed824ca038de94555a",
    h "297eb1e804394748bc2fbd979f31d3d13d5b3ec9",
    h "4b6c26dae0179fac07375e6ce2b8319153432c91",
    h "7846c405b520e6bd8e8f4124a200f1c54e39700a",
    h "1213fb16116467d2bcc6be472d9871dbe667b3ea",
    h "9e15b40e045b7d633685bd76600623728e98d84f",
    h "b34aae45aa941e9a9047d263481d7e8897d75419",
    h "aea503023f35249005434f83b1e5b2f85676a9b6",
    h "4acbae413e8acd76a2ed98e9aecefc8118580584",
    h "a582bf860e90f8313f17d3f248af69a5411e5dba",
    h "3b23873c82c91d86b88072a940d9120d78a2856b",
    h "44257cc1fe5e4df424956167a9bd2017b899e7ba",
    h "f24fcd2462b837c091f710293d3e91eaf1bd6763",
    h "a0e5ee241ae06442cf611086e3b59e9dfde1a28f",
    h "3d0779353bd3614a076311d907b68d069f1f0359",
    h "e31aa4c27af54cb561ad1abec53b8b631ba92cb3",
    h "e7a2e92f4d7c465b1ca7c2268c3b72c770c882e2",
    h "456f799ea296cd73e5f615f8cbce0284a4ef9b79",
    h "08346bb5931abaeb053ecfd251773b4fb5de76a3",
    h "910b54286651df0bb70e9339a0bbfe074bb4bfe6",
    h "d51e7c4a173d246fc93511b7d81f19d5fbd9bf53",
    h "3725b1405806daacdae03ac3c261efa42fa4f541",
    h "bdef6ff927761289e40d9e732754fc8e9c55b257",
    h "5b09f2141d3ab46791a1de626c1bfff172108f38",
    h "817802d7dc7cef1990ccbca11f260bcc1e5d9e17",
    h "bafe48d27c19e3632995b35cd9357742a687dc25",
    h "2798b0deb45c2269f5d63de8fa1ac343d2f837dd",
    h "485af5a8c364faee07af4b5e5b84fc3ae23ff629",
    h "9017baee40c18ef25baa60aea8e372cc33e6ceef",
    h "b25ed44aeddb9ccfe6eff217daf940be8a80165e",
    h "e2b87f1fbfdf636982b76d00eb59b91693fa65df",
    h "5cddd15184090b5025bcb7a2a1c7e59fa55016a5",
    h "f17586d4a62bfe1f13f292313ea1c69caf3685a3",
    h "d8b13489ce6b20676ee0597160aa83d51ce6cd8f",
    h "860863c9cbf568ca8ee5bf77bf2fcd78890bbfa2",
    h "664cee64da1e8fd672cf9cb93dd69d643c6bc99d",
    h "a1a79fa34a3602db1f627a23118e1138aab08643",
    h "28aed267b2ac85100635d716a14874c6c4362ae4",
    h "fccfcc78514791d331872494ac5cf24b4f575819",
    h "da8cd4662fee6fe19bf427611fc8fb8aea44507a",
    h "a1dd0baf986d511290b66e793e36f5dfc7fee834",
    h "72830844ee2266190c3dde720ccb1c724c0bbb65",
    h "200980892340322aaa121eb8b746a41572405b23",
    h "4b978f1af27c8e1377a49ff1410ecedf8333f819",
    h "6fbb82a3091d738c6bf44ec544ce96bef396d2d7",
    h "29674e2391d13c333f258b91a871c006d935a839",
    h "66eee3901c898148526c5a55ab5ce036a5fe0a25",
    h "e69631104d17afd668c2b83438a49908656807d0",
    h "fb3fa3309332b0c671ad196ae67ca3138c94cede",
    h "46baec4489fb296f9aa57276dee7ad0125da9a47",
    h "45a2ca22010114bfe5739b5c4802c9306cfb1ca3",
    h "b817b44e5b1c7eb6b6df1d09370f98c964ee9b82",
    h "60f0c7115d39f42d27e13a747e49e3f306a9bc55",
    h "f9af1837dbf8ccffef88be5debdb41790dd00ef7",
    h "18cf383f03637f4a38c9f7bb05d18bcd7840a82b",
    h "f8401462feeff98739a1864f716e38f83e8d0829",
    h "b1a6c07fd0f822a1398ef8f5c5be044978a300a5",
    h "b055aeb698b647830b6ffc7bb6e4693ad399cd2b",
    h "07fd4966af84ee8688f3a7d221824f25c6503c97",
    h "22c2739a3a7ad36f697d336b6e481dc0b06ceb15",
    h "1ac2860ef419f8472a1b573bd962fa7020c11729",
    h "f97dcf1139461d4e143ef74cd361f5112b2a10f2",
    h "6c2e4536bba0a27bf1eae1b6e0f875fdba7c9f2b",
    h "d02a0d3570a5e5ad649516becd79ee9d6af66d1f",
    h "4c96ab21cb710b59c048af5c3b606d17b47c4926",
    h "26ee7d235c90a61924b1f052d2aaf9c86813df0f",
    h "010dca73a83a1a6e62954021fdd600eb3e9bdbcc"]
  ngroups := 3
  evs := [.grp 0 4 [7, 1, 0], .look 0 2 0, .look 0 1 1, .grp 1 2 [6, 2], .look 1 1 2, .grp 2 4 [5, 4, 3], .look 2 2 3, .look 2 1 4, .look 2 0 5, .look 1 0 6, .look 0 0 7, .free 8]
  gates := [⟨false, 58⟩, ⟨false, 59⟩, ⟨false, 59⟩, ⟨false, 59⟩, ⟨false, 59⟩, ⟨false, 59⟩, ⟨false, 59⟩, ⟨false, 59⟩, ⟨false, 59⟩]
  fresh := h "0262568f787e76d10c82ed5ce2535d29f2c0f9504623ccc3ecf21bf3676a766611"

/-- The bytes of the script, as `ilock.script_of` builds them. -/
def script : Bytes := h "14a02363e0a884e4afe816b10da0f42208a812cc01140b32c75fded218a2bbe23cd9962911a3acb749ea14c1fbaa31183ec16ec83058b9e59bf8d648052cc414d28822f08c79404e6ab846c9b71010b841c0b3ed1464d045c855b0490a2dae59b0bb969aa6feed0d8e14febd1369e88253b65f94465574f4e3b04b80c74c146fdad15ea211e7cb416ab423d339feb859274ecd14312f60ab0062aea08e19d1b7dbc6ff3ce11b9777147481c8125002695b569462d5d567daa7ae3dd7ac14c859fa257cc03893ab65d36cabebe6de947287e714b2db3fb94a41e4cf78f8d22c581a7ff8fe7e77bd14a0401d373895732fba74fbb0437ec5c9c2128e54148fad456e88ef1a9b90e8760d84eadb932ac6d8e0146ca7780ecfeb5b6bd9331321d8243cd9b90ad1c21411455b4f3bd6d46473678c9997ccc40cf24894ad14b0ae5fde05a16c3d4dbf36ed824ca038de94555a14297eb1e804394748bc2fbd979f31d3d13d5b3ec9144b6c26dae0179fac07375e6ce2b8319153432c91147846c405b520e6bd8e8f4124a200f1c54e39700a141213fb16116467d2bcc6be472d9871dbe667b3ea149e15b40e045b7d633685bd76600623728e98d84f14b34aae45aa941e9a9047d263481d7e8897d7541914aea503023f35249005434f83b1e5b2f85676a9b6144acbae413e8acd76a2ed98e9aecefc811858058414a582bf860e90f8313f17d3f248af69a5411e5dba143b23873c82c91d86b88072a940d9120d78a2856b1444257cc1fe5e4df424956167a9bd2017b899e7ba14f24fcd2462b837c091f710293d3e91eaf1bd676314a0e5ee241ae06442cf611086e3b59e9dfde1a28f143d0779353bd3614a076311d907b68d069f1f035914e31aa4c27af54cb561ad1abec53b8b631ba92cb314e7a2e92f4d7c465b1ca7c2268c3b72c770c882e214456f799ea296cd73e5f615f8cbce0284a4ef9b791408346bb5931abaeb053ecfd251773b4fb5de76a314910b54286651df0bb70e9339a0bbfe074bb4bfe614d51e7c4a173d246fc93511b7d81f19d5fbd9bf53143725b1405806daacdae03ac3c261efa42fa4f54114bdef6ff927761289e40d9e732754fc8e9c55b257145b09f2141d3ab46791a1de626c1bfff172108f3814817802d7dc7cef1990ccbca11f260bcc1e5d9e1714bafe48d27c19e3632995b35cd9357742a687dc25142798b0deb45c2269f5d63de8fa1ac343d2f837dd14485af5a8c364faee07af4b5e5b84fc3ae23ff629149017baee40c18ef25baa60aea8e372cc33e6ceef14b25ed44aeddb9ccfe6eff217daf940be8a80165e14e2b87f1fbfdf636982b76d00eb59b91693fa65df145cddd15184090b5025bcb7a2a1c7e59fa55016a514f17586d4a62bfe1f13f292313ea1c69caf3685a314d8b13489ce6b20676ee0597160aa83d51ce6cd8f14860863c9cbf568ca8ee5bf77bf2fcd78890bbfa214664cee64da1e8fd672cf9cb93dd69d643c6bc99d14a1a79fa34a3602db1f627a23118e1138aab086431428aed267b2ac85100635d716a14874c6c4362ae414fccfcc78514791d331872494ac5cf24b4f57581914da8cd4662fee6fe19bf427611fc8fb8aea44507a14a1dd0baf986d511290b66e793e36f5dfc7fee8341472830844ee2266190c3dde720ccb1c724c0bbb6514200980892340322aaa121eb8b746a41572405b23144b978f1af27c8e1377a49ff1410ecedf8333f819146fbb82a3091d738c6bf44ec544ce96bef396d2d71429674e2391d13c333f258b91a871c006d935a8391466eee3901c898148526c5a55ab5ce036a5fe0a2514e69631104d17afd668c2b83438a49908656807d014fb3fa3309332b0c671ad196ae67ca3138c94cede1446baec4489fb296f9aa57276dee7ad0125da9a471445a2ca22010114bfe5739b5c4802c9306cfb1ca314b817b44e5b1c7eb6b6df1d09370f98c964ee9b821460f0c7115d39f42d27e13a747e49e3f306a9bc5514f9af1837dbf8ccffef88be5debdb41790dd00ef71418cf383f03637f4a38c9f7bb05d18bcd7840a82b14f8401462feeff98739a1864f716e38f83e8d082914b1a6c07fd0f822a1398ef8f5c5be044978a300a514b055aeb698b647830b6ffc7bb6e4693ad399cd2b1407fd4966af84ee8688f3a7d221824f25c6503c971422c2739a3a7ad36f697d336b6e481dc0b06ceb15141ac2860ef419f8472a1b573bd962fa7020c1172914f97dcf1139461d4e143ef74cd361f5112b2a10f2146c2e4536bba0a27bf1eae1b6e0f875fdba7c9f2b14d02a0d3570a5e5ad649516becd79ee9d6af66d1f144c96ab21cb710b59c048af5c3b606d17b47c49261426ee7d235c90a61924b1f052d2aaf9c86813df0f14010dca73a83a1a6e62954021fdd600eb3e9bdbcc01757a01587a01547a6f94947a0281007aa6887a015479a9887a015679a988016c7a01597a6e94907a017b7aa6887a015979a98801657a01617a015d7a6f94947a01777aa6887a015d79a9887a015f79a9887a016179a9887a016379a9887a016579a98801677a7a016879a9886d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d785379ad537982013a8878adabadad785379ad537982013b8878adabadad785379ad537982013b8878adabadad785379ad537982013b8878adabadad785379ad537982013b8878adabadad785379ad537982013b8878adabadad785379ad537982013b8878adabadad785379ad537982013b8878adabadad785379ad537982013b8878adabadad210262568f787e76d10c82ed5ce2535d29f2c0f9504623ccc3ecf21bf3676a766611ac"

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

end TagFirstLevel64

end Gate
