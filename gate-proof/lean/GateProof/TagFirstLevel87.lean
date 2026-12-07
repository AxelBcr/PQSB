/-
TagFirstLevel87: the candidate with tags over groups, checked first, interleaved, given as its bytes. Written by
`gate-proof/check/tagfirst_instance.py` from the builder; do not edit by hand.

The row of target 87 of `research/tagfirst/levels/levels.json` on the branch `tagfirst-levels` of
veilgets/test-pqsb-stuff, with the published spend leaving at most 1 arrangement.
Built by `ilock.script_of` through `irun.ILock` (research/tagfirst/ilock.py of commit 33dbd7b with this repository's qsb2, the files of tagfirst-import (5de2bce), read from pqai-btc-everything/implementation-app) from the public test label 'tagfirst check'.
Its secrets follow from that label: a test lock, never to be funded.

2,686 bytes, schedule `AllBlCllllf` with joins `422`, 8 positions that ask [55, 59, 59, 59, 59, 59, 59, 59] bytes,
113 commitments, 3 groups. The events are those of `ilock.events`.

`bytes_eq` and `parse_eq` are checked by Lean's kernel, which runs the model's script and the parser of
`TagFirstBytes.lean` on these bytes (`decide +kernel`, no axiom). `ok` is what `tlock_sound` asks of the schedule,
also by the kernel. `sound` is `tag_bytes_chain` for them.
-/
import GateProof.TagFirstCases

namespace Gate

namespace TagFirstLevel87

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
    h "a7877e702ab727c4855fef5488c51ea8fedf5412",
    h "3adb49f537995dab88510f0a3125b133f8c2df33",
    h "c0e2d772a9c35de830f5f9cb4d326476c56d54a5",
    h "52e00227172d942f0477d617383a058e384062c0",
    h "6d5908b0661812ce240dea011220bbe5d707a83e",
    h "05ec35e3eda17475fe81fc2f486d5741de97b5fe",
    h "cb19003da816ff1ed47af597c631862b0c09a0db",
    h "7e01b413baea8feda765dad5047a4a6409c0b7c9",
    h "60723cc0ecdd94f266f768eb47faf4ce3753b42e",
    h "c675aa3a8ee19759dc55711cc2a286ffd42fba84",
    h "80108b26c34010c30d827c6dd730ea7aeeb0d143",
    h "8ba46f6412e0400380c983e47cfc69f4fe7800b2",
    h "5cb52dd2decca8ae14faf56438ac8eef238deb95",
    h "e4fdbdd5dea66af38f11d5519a92069e51ccdbc5",
    h "3d3f8cdcade9189e823cec73d00b27ac3348ffd5",
    h "c09899d2e5fbdfcad4400831ea4abc4a17e6c4e7",
    h "528a0b5a074effc5394f3f6ba535fd304f492d84",
    h "47cd2e0b4209afed27829e8da04aabb595111303",
    h "1cc82ea63815047f68b6c44ed789e2a5273c16e7",
    h "cea675d4e89d3bee84789fa0ae234e0e48eb50cd",
    h "fdf831a3b276aa888a57daad0c3b6dec45c93228",
    h "8a80b40c4955bd6c50145f6bb583141821825744",
    h "85e57be994a6d70291685accb0c758122eaea768",
    h "491d312236024bd9c1832d2459990b8c52021e57",
    h "37496fb20e19de4c554d9c7f893be199acbdfc5b",
    h "9ef86ca2c9dbf6236f036d49e1b167f08208ec35",
    h "828f8cc124c3b6897cad6b9a207ac5552529ba82",
    h "06c9760aa97c33a0b6a7cfa7a8443ce8088fc474",
    h "9a993464eb0207b7fcf92a7c98fa122335da2314",
    h "3e047e2447001e2eb4c3d3645a1da1a3a812782b",
    h "8ed5be1686cc4c1291b00514c84e9c37eb6db671",
    h "79d85af6dd79ede1383766748fc7095a26fa088a",
    h "b197576682ea03c9c3cee84f1444e53d7133595a",
    h "d96da68d2386f69e45d3e5e7ac1843fac0868396",
    h "dfc7e72cf5ef606fa4629269310a0a109624fd50",
    h "23c19e40a03336a900d914bb634f71c14a01d7e2",
    h "513745cc289f1b4bc2067051a9169bfd2f546065",
    h "b229953ea056249ed39a6ea1bbfbaf28fb08b5ad",
    h "1903b61252d715e4ee5f7934eaf9589ac1d43d02",
    h "aed194dcfac634b7ae86e38f643cd3118e6652d9",
    h "e25e1a39a5a1b5b87529acd29065f10ead53a76d",
    h "41d48cf4fc40dba75341f754239c84ac906a5705",
    h "12c32beaba34da1a3bc684857398874fc1f382bb",
    h "d0ae0f6abeae42fc8fc0db268a396c431e4a9380",
    h "859b887dde88fbe1a371da0c0c739e14daecab59",
    h "fdbc1468e14e4088c92ed2e4e12d4f885922c99c",
    h "a5e84f46bba2a5249497e4e27e09eafe14c37c99",
    h "ed959051be20968b9b45373c611b24d1d0206576",
    h "1cf683e837fdfcc075deb6444972d2c32c72f9cc",
    h "3138aa09d2515a85017eae8f65350e5c532199c1",
    h "3368deb52aa9e1eec761ed989def336174acf03c",
    h "d43ae997784b43bc9ad0ec732d8112b9e6239a49",
    h "df4089178a2c14cfb585c3e0e8bcb9e0ff298552",
    h "78b80d6a60bb1ac99febde1f51b8a258ae1c4628",
    h "7e3238506744689261439854ca3ae1949a2a910a",
    h "072e361ac48e3c218895b11073326f5e500e820a",
    h "1af551680c566d7bccfd096debf3bd07e07b568b",
    h "44ee4ab75ad3c93e5208f3b366bc53e5e9faf887",
    h "eee40b0bc98233427dab3ddd2216b89494ab161f",
    h "c44e4aa8b8b51daa34e42a59ccb0e2850f998a70",
    h "2f78913f6b29e30364b8e8f79968ed9d7443be91",
    h "6662075f5cd43776b2faa3e2beead6a1c4d7b4e7",
    h "e9f00989fd0fca6d07d517a140449cd376d26492",
    h "549feb71602023ee8b8dc83afa4eab69456b4e3e",
    h "9229b31fff4fa3a6e42bc90fdf0f181879f9d50a",
    h "43cdd229d2f1280eac7b1e54cd2abdba941358b5",
    h "49b1882e66386f4257431d45f81be6a177a77360",
    h "8e4516a4bd5f0045f85990611b326a4a7e9cf92f",
    h "82c1c03bf1944af0ac8d4b432a75a75448459930",
    h "c233e893302374c787c38507793ebf63e32b66c4",
    h "7ace2ca710e0936a9d49372db2e1b7a7a932aa66",
    h "6c4e8698a3e7b94674ed4aa136275e7c8ace1ef9",
    h "142da2a5ca324e546533d4b007224cb003f13df7",
    h "73469b7761edd13fa1d8d8c5add2652234fa5882",
    h "cb420b24f8004c3634b7b795998a0d5cd1b17dbd",
    h "c1c9c7c3549e2022cee34f2632aa383a48d836a8",
    h "d934cf85253242a5849abd7067d69d5f1cd413d2",
    h "340b9b64162490a258412cecdd08e1629c284d23",
    h "6233501f6fd8eb930f7a487abf5a37b941f16ea6",
    h "9f7b4a0366c9aa5b0edf0b71734a1a3aa89df2f7",
    h "8a275729b952713fa690dda0b16b070f3b25725a",
    h "5349f3f279ff28d6d7cc8d64f3c7fdde1e8a2232",
    h "298319e41950f8368ee5ca1f88104f9941298413",
    h "a38eddb3079fe9a0da599e81ed601cc8df2a56cc",
    h "ab6f1ae5baa6644f6a20d2bacff7423b81f291b8",
    h "28e2b3cbcf775518d27d6988e6ae5271078f80e8",
    h "6a3ab5c40ee236e61fc03006e4d2be3e4962c463",
    h "a80bbe8daaffe4266a86ef24df29581396c1336e",
    h "84bf3be4612aa2890a17cd6bbde7f542c5021056",
    h "4b3af9dd1166c4ef1619e7411a5deb369dfe49a1",
    h "e17e06dfc021033ad99745e463fd156cbc97c63f",
    h "42d918287be16a113364f454208cb7fd9037c3d0",
    h "22db7422bde46817514bc035a5bc761818456e44",
    h "2948e4f0c764d78861d28a6bdc62197f32e4b28a",
    h "ce331a1ad63f0b4b002daa4db848c345278b50fe",
    h "d94a295344a191ed826459ad95e7e7b76ddd12f0",
    h "865580b41e294a7d89f9a9b69d2b4e64452ce141",
    h "2b913e3afe38028fa46cc833740c3ff98c9bca0d",
    h "9be48d8d6bd8c5dea32abb2560e2c10a3c4b499f",
    h "59e1e0ae8c734daebe987bb5064067dafd7ccb8d",
    h "0110246e3046d40e6c2dcdba990a73c3d3815784",
    h "a5cd9277483a0b69c359d741034ef264db73fcf8",
    h "a6da90986771998dc744d2872ef42e8d4235fd3b",
    h "cbb60e90fc27fee17a9ee09051c892e60b5ea912",
    h "b229efb0504f029382f13c69dea6733be6fe602e",
    h "268fdf41536a11805ee6c3b624e646164c236e0d",
    h "c12766d7b5654ad67395345c6f1097d50c0d8c55",
    h "ae6ca98c7c9f780e987c65692eea51467e4d373e",
    h "e0ca1c534656c6f04442736384d8b2634323809e",
    h "12cc9e7778e6c91fdb5854bf91175332ae0c79fc",
    h "224184276f1843b3066c585d3d8e1db068cd7228",
    h "f0a4381b8da4ddf7194a21cf2065f45ef752f1d2",
    h "fe1100b77fb3506f145d0e174deae5eb7bb587c3"]
  ngroups := 3
  evs := [.grp 0 4 [6, 1, 0], .look 0 2 0, .look 0 1 1, .grp 1 2 [5, 2], .look 1 1 2, .grp 2 2 [4, 3], .look 2 1 3, .look 2 0 4, .look 1 0 5, .look 0 0 6, .free 7]
  gates := [⟨false, 55⟩, ⟨false, 59⟩, ⟨false, 59⟩, ⟨false, 59⟩, ⟨false, 59⟩, ⟨false, 59⟩, ⟨false, 59⟩, ⟨false, 59⟩]
  fresh := h "03713ce1e7a298747bceec3c4b76f49303909849336cd4708ec94a68b9d23ee30e"

/-- The bytes of the script, as `ilock.script_of` builds them. -/
def script : Bytes := h "14a7877e702ab727c4855fef5488c51ea8fedf5412143adb49f537995dab88510f0a3125b133f8c2df3314c0e2d772a9c35de830f5f9cb4d326476c56d54a51452e00227172d942f0477d617383a058e384062c0146d5908b0661812ce240dea011220bbe5d707a83e1405ec35e3eda17475fe81fc2f486d5741de97b5fe14cb19003da816ff1ed47af597c631862b0c09a0db147e01b413baea8feda765dad5047a4a6409c0b7c91460723cc0ecdd94f266f768eb47faf4ce3753b42e14c675aa3a8ee19759dc55711cc2a286ffd42fba841480108b26c34010c30d827c6dd730ea7aeeb0d143148ba46f6412e0400380c983e47cfc69f4fe7800b2145cb52dd2decca8ae14faf56438ac8eef238deb9514e4fdbdd5dea66af38f11d5519a92069e51ccdbc5143d3f8cdcade9189e823cec73d00b27ac3348ffd514c09899d2e5fbdfcad4400831ea4abc4a17e6c4e714528a0b5a074effc5394f3f6ba535fd304f492d841447cd2e0b4209afed27829e8da04aabb595111303141cc82ea63815047f68b6c44ed789e2a5273c16e714cea675d4e89d3bee84789fa0ae234e0e48eb50cd14fdf831a3b276aa888a57daad0c3b6dec45c93228148a80b40c4955bd6c50145f6bb5831418218257441485e57be994a6d70291685accb0c758122eaea76814491d312236024bd9c1832d2459990b8c52021e571437496fb20e19de4c554d9c7f893be199acbdfc5b149ef86ca2c9dbf6236f036d49e1b167f08208ec3514828f8cc124c3b6897cad6b9a207ac5552529ba821406c9760aa97c33a0b6a7cfa7a8443ce8088fc474149a993464eb0207b7fcf92a7c98fa122335da2314143e047e2447001e2eb4c3d3645a1da1a3a812782b148ed5be1686cc4c1291b00514c84e9c37eb6db6711479d85af6dd79ede1383766748fc7095a26fa088a14b197576682ea03c9c3cee84f1444e53d7133595a14d96da68d2386f69e45d3e5e7ac1843fac086839614dfc7e72cf5ef606fa4629269310a0a109624fd501423c19e40a03336a900d914bb634f71c14a01d7e214513745cc289f1b4bc2067051a9169bfd2f54606514b229953ea056249ed39a6ea1bbfbaf28fb08b5ad141903b61252d715e4ee5f7934eaf9589ac1d43d0214aed194dcfac634b7ae86e38f643cd3118e6652d914e25e1a39a5a1b5b87529acd29065f10ead53a76d1441d48cf4fc40dba75341f754239c84ac906a57051412c32beaba34da1a3bc684857398874fc1f382bb14d0ae0f6abeae42fc8fc0db268a396c431e4a938014859b887dde88fbe1a371da0c0c739e14daecab5914fdbc1468e14e4088c92ed2e4e12d4f885922c99c14a5e84f46bba2a5249497e4e27e09eafe14c37c9914ed959051be20968b9b45373c611b24d1d0206576141cf683e837fdfcc075deb6444972d2c32c72f9cc143138aa09d2515a85017eae8f65350e5c532199c1143368deb52aa9e1eec761ed989def336174acf03c14d43ae997784b43bc9ad0ec732d8112b9e6239a4914df4089178a2c14cfb585c3e0e8bcb9e0ff2985521478b80d6a60bb1ac99febde1f51b8a258ae1c4628147e3238506744689261439854ca3ae1949a2a910a14072e361ac48e3c218895b11073326f5e500e820a141af551680c566d7bccfd096debf3bd07e07b568b1444ee4ab75ad3c93e5208f3b366bc53e5e9faf88714eee40b0bc98233427dab3ddd2216b89494ab161f14c44e4aa8b8b51daa34e42a59ccb0e2850f998a70142f78913f6b29e30364b8e8f79968ed9d7443be91146662075f5cd43776b2faa3e2beead6a1c4d7b4e714e9f00989fd0fca6d07d517a140449cd376d2649214549feb71602023ee8b8dc83afa4eab69456b4e3e149229b31fff4fa3a6e42bc90fdf0f181879f9d50a1443cdd229d2f1280eac7b1e54cd2abdba941358b51449b1882e66386f4257431d45f81be6a177a77360148e4516a4bd5f0045f85990611b326a4a7e9cf92f1482c1c03bf1944af0ac8d4b432a75a7544845993014c233e893302374c787c38507793ebf63e32b66c4147ace2ca710e0936a9d49372db2e1b7a7a932aa66146c4e8698a3e7b94674ed4aa136275e7c8ace1ef914142da2a5ca324e546533d4b007224cb003f13df71473469b7761edd13fa1d8d8c5add2652234fa588214cb420b24f8004c3634b7b795998a0d5cd1b17dbd14c1c9c7c3549e2022cee34f2632aa383a48d836a814d934cf85253242a5849abd7067d69d5f1cd413d214340b9b64162490a258412cecdd08e1629c284d23146233501f6fd8eb930f7a487abf5a37b941f16ea6149f7b4a0366c9aa5b0edf0b71734a1a3aa89df2f7148a275729b952713fa690dda0b16b070f3b25725a145349f3f279ff28d6d7cc8d64f3c7fdde1e8a223214298319e41950f8368ee5ca1f88104f994129841314a38eddb3079fe9a0da599e81ed601cc8df2a56cc14ab6f1ae5baa6644f6a20d2bacff7423b81f291b81428e2b3cbcf775518d27d6988e6ae5271078f80e8146a3ab5c40ee236e61fc03006e4d2be3e4962c46314a80bbe8daaffe4266a86ef24df29581396c1336e1484bf3be4612aa2890a17cd6bbde7f542c5021056144b3af9dd1166c4ef1619e7411a5deb369dfe49a114e17e06dfc021033ad99745e463fd156cbc97c63f1442d918287be16a113364f454208cb7fd9037c3d01422db7422bde46817514bc035a5bc761818456e44142948e4f0c764d78861d28a6bdc62197f32e4b28a14ce331a1ad63f0b4b002daa4db848c345278b50fe14d94a295344a191ed826459ad95e7e7b76ddd12f014865580b41e294a7d89f9a9b69d2b4e64452ce141142b913e3afe38028fa46cc833740c3ff98c9bca0d149be48d8d6bd8c5dea32abb2560e2c10a3c4b499f1459e1e0ae8c734daebe987bb5064067dafd7ccb8d140110246e3046d40e6c2dcdba990a73c3d381578414a5cd9277483a0b69c359d741034ef264db73fcf814a6da90986771998dc744d2872ef42e8d4235fd3b14cbb60e90fc27fee17a9ee09051c892e60b5ea91214b229efb0504f029382f13c69dea6733be6fe602e14268fdf41536a11805ee6c3b624e646164c236e0d14c12766d7b5654ad67395345c6f1097d50c0d8c5514ae6ca98c7c9f780e987c65692eea51467e4d373e14e0ca1c534656c6f04442736384d8b2634323809e1412cc9e7778e6c91fdb5854bf91175332ae0c79fc14224184276f1843b3066c585d3d8e1db068cd722814f0a4381b8da4ddf7194a21cf2065f45ef752f1d214fe1100b77fb3506f145d0e174deae5eb7bb587c3028f007a01777a01737a6f94947a029b007aa6887a017379a9887a017579a9880286007a01787a6e94907a0295007aa6887a017879a988017f7a017b7a6e94907a0291007aa6887a017b79a9887a017d79a9887a017f79a9887a02810079a9880283007a7a02840079a9886d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d785379ad53798201378878adabadad785379ad537982013b8878adabadad785379ad537982013b8878adabadad785379ad537982013b8878adabadad785379ad537982013b8878adabadad785379ad537982013b8878adabadad785379ad537982013b8878adabadad785379ad537982013b8878adabadad2103713ce1e7a298747bceec3c4b76f49303909849336cd4708ec94a68b9d23ee30eac"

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

end TagFirstLevel87

end Gate
