/-
TagFirstNear72: the candidate with tags over groups, checked first, interleaved, given as its bytes. Written by
`gate-proof/check/tagfirst_instance.py` from the builder; do not edit by hand.

The row near72 of `research/tagfirst/levels/near.json` on the branch `tagfirst-levels` of
veilgets/test-pqsb-stuff (the lock nearest the shipped level 72), with the published spend leaving at most 1 arrangement.
Built by `ilock.script_of` through `irun.ILock` (research/tagfirst/ilock.py of commit 33dbd7b with this repository's qsb2, the files of tagfirst-import (5de2bce), read from pqai-btc-everything/implementation-app) from the public test label 'tagfirst check'.
Its secrets follow from that label: a test lock, never to be funded.

2,686 bytes, schedule `AllBlCllllf` with joins `422`, 8 positions that ask [57, 59, 59, 59, 59, 59, 59, 59] bytes,
113 commitments, 3 groups. The events are those of `ilock.events`.

`bytes_eq` and `parse_eq` are checked by Lean's kernel, which runs the model's script and the parser of
`TagFirstBytes.lean` on these bytes (`decide +kernel`, no axiom). `ok` is what `tlock_sound` asks of the schedule,
also by the kernel. `sound` is `tag_bytes_chain` for them.
-/
import GateProof.TagFirstCases

namespace Gate

namespace TagFirstNear72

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
    h "a9d529f9719bc74a38915d6b4ab9594b4cb494e4",
    h "827ac6d6ca1f90ce8f2e50e9cfc6ed15195ea4a7",
    h "3e9d24f3f142880a614d4d892c4879413280c611",
    h "d1bf6c3b43d055c409744866545d0100d8b52127",
    h "30af86db7cb67d2c8d1c08320c601f4fc16a0776",
    h "189e10b2ec1f06943456f0dd1b6a9a493cbd9de8",
    h "259f31f5fd7f22605672cf16d26bb7e103972cc8",
    h "9b5dc6cd877b79176b1187158c20622e5de77e6a",
    h "91833f0bce2f533101787a71dcde3aa3f9d0d9aa",
    h "78521c672830fc6393eae38b5ef61164c9e77582",
    h "749a0cb292f8642a79eefdbabecfe4e4b0536217",
    h "c98f4df9233986c01543ac8f3321809defea9dc9",
    h "c4aca88c39a796e66ed326000a6655b608778ae2",
    h "50a9f84e6ebb23edf9a32ab12453c10ceb605c12",
    h "a11a2083dfdd3cd0678d85aeb3e4b04f777a8224",
    h "a7580c9aa610bce8c1844ec137e6d62ea0803d5e",
    h "ed159e7f76afcb98f256c2cbd8c88484950fd5a9",
    h "277462b6bb21648614e4d210ee8bf64f83c9f959",
    h "f4d60eb00f5ef258d098095efb612059bc71e049",
    h "0208d100f8f0ea2bf5e0dcf0fe83ea6ac91dc0b0",
    h "a8885d091a8caaa6b90d30798cea69367d96db88",
    h "0e34adb24cd72e3b3cf85e5b1a9712f6c534e790",
    h "2d1469af5ffd50cc0a8b347664a1abf5713d952f",
    h "87fa83d34595a20082707b0910523d2a0b8defb1",
    h "0092e123ed49a36baf224e1a48d586d84cdbea07",
    h "b5036aa34317654cc139c323ddb36e920b11d5ec",
    h "d2ee21681e445429571363c837f1164aa4a13838",
    h "f752cbae2bb3bd39bb548fac5f8c507e6e0663c9",
    h "49fef0577220b323cededec7b09dd55a68328b3a",
    h "41f974abee310071df2bd10bd54f822462b9b9e6",
    h "949697f613fac540b4cddbb16c18668e7a9e3efc",
    h "e97fac1585ead1776920a44acfab7ea6493719c4",
    h "25b564378d6e4045af52b4289f06e1d9425e5346",
    h "ba84e61a6c752fd83ed36991a4645b558309ca5c",
    h "8476e3967741e8d1f0de501b51632bdbb7004b6f",
    h "7ea878599dad3eedc8b40f9e73e7fe82fd6c289c",
    h "755a16613d221af60f2d1ea0e3758b304b5a8550",
    h "49dc2df9f735ed82b66fd2b879d8e155b35e8882",
    h "f4c2dcf3989a48532f9f3e273fc6a85549856788",
    h "d5a020ae709040e4a3061222993340b1642f62e2",
    h "1f5c65198e3e632b296596b2bf8d6655c030d45c",
    h "a71e28adcad7d17ff77bbbf8fe7a595afb1b831b",
    h "5555e2648210f8eb3790ff3955cb338d54528f7a",
    h "f561cb3b886d59e44f1725470e926956337e033e",
    h "d3eb9a36cd91fe37728a3d59e01bfc5258c9ddc9",
    h "6c3a39abb9d54f60a4cc6253031c5cb50f967014",
    h "b02244c151c7a3a84a573c979ca62dea4e55720b",
    h "73041894c70c97621e721d9e91d9a41904b16080",
    h "c9f79f8b1f35cabd8b7d8bf8870f187e6f7b64ca",
    h "ace8268e2935fc6597d10322dcc93631460c9cff",
    h "c11b251c3f54a14d999345637932faa6218e2d79",
    h "13d611d8c371444521f7fd6520cd871b98395b54",
    h "66a23ce4576fcba72b61c369af172bd0d80b480e",
    h "452ead4c2749289a52b0e6b32de22e4de46f6c61",
    h "8e694ab37bbd9103b5156fb438becf04d1b8417f",
    h "1b93ddf21718cb6384e3245d6706478dd9110085",
    h "7f0356ba5928adfeca6c346a741e51e33cbce87f",
    h "bd8137bf77f054b9eed5faa7e7d679cb47e83df8",
    h "996fc8b6c07dbde3018e60cfd12fed79a5ead23c",
    h "14d73964c1e32ce04aae0397a3e9b90185bedceb",
    h "c022566812c551498e2164a94faf29608fa7b90b",
    h "1712629c5a864b791b71837f2e80b59be16d6612",
    h "e30559a6e03d819a64e62ff9dfaa5e4070b16342",
    h "c753771677bdab07790df244398e31c5c1013403",
    h "546f5b78e219af5ee6b2bc5f9559367d2dce440e",
    h "050a04a7ff6498e6bd2df8c497e23579840246b7",
    h "2f79cc706300046f7dfef11402b19dc0d2ea515a",
    h "5ba3ef3f415d2c93804c9baafc7a0237a62f9ace",
    h "4f2cdf17990d0289afb489ae67a4a9e66c213960",
    h "a7c6ead376ad047dde098e7a84c1254ae8180a5d",
    h "b940bb8991df1c9697367765181f313b9db67f02",
    h "4be549c037ddc9e808c322d6c7488785633fdc5b",
    h "423fe925bad8382ac39e77ed84dab8e1b9a55554",
    h "7ed32cdea2fea8b20e84e4b5f6d15d6431113817",
    h "4b6d2fc72d0749ce4caf4cf1d8ab59008d64ee58",
    h "483c8dd3b82f2617946df39b89dd4614e6ce1596",
    h "8a9a040ea477f38cc80ca04cef664549998274f3",
    h "f9a4db1edff777f8a3c877023c2b4e20bf3879c2",
    h "f73ef4efd14a7be1d89e494b46be7bd8d20fd1c4",
    h "3b5fec0862e9dca584626ed6e8caf25c7ca1813c",
    h "659396325f23bb3f98eb59ee072d9be765b220e7",
    h "66f63833bbf01f3cd6f13e0e474f8ac1a874a545",
    h "2c38e34b5349251c66e751f6a8b610216cec934d",
    h "29155553397146b804274478a6f159469f3286e1",
    h "092f45438239bc4eb60573e73a3113c0fbcc41cd",
    h "ae724d2cf09b0d91752675a0f272b0741cd3fe26",
    h "b69af14cba4a19e80cbb0af7cc225bd29fb28028",
    h "5feb25c996c92ffa633f911c8480bab675c736d4",
    h "a1ab6140b58c53fe60c7ec5a4655b61f0a0c1705",
    h "62527118aa6d4a311149233a0cb592958c775bf8",
    h "78d04f4ab714eb936692f3615571e0397f583ece",
    h "64268f7a987659201a584e7246f401160b7b21d6",
    h "30099176ec64e6c19f5ee958ef004732ce67dcd0",
    h "b9a082b1363eaa079c53baa6358d6616d5d84d7f",
    h "134e9119aaa1bea5810939212e6797ae533bb728",
    h "9b1e745ebaa5baf985367daf0e50f67037754899",
    h "c17d4b852422a41c8893000af61413041e542627",
    h "ebefdad92964a1ba9c5a12793d8d2fe6197c0fb0",
    h "d6a9cff8676f57b0a8ad1bbd72045bfac0e977c0",
    h "48d11d1b176af8b9e417fd21b1df0fcea20090e4",
    h "ad20a5062dcb117dbc533c5b01768187f7ca2812",
    h "d4b82faacf2d43e254614a3d0f30a702790ebce2",
    h "20f138c55d9d255ec58e94f69be1fafafc23c382",
    h "7795d3b93512bd76967aaeed9372f5961458683e",
    h "55469fd6391c34adc111df7d96701834aa0ba84d",
    h "18126df56362e96a7896fe7fc6fd179ad9a4a700",
    h "880fac8974c95b9d16b9cc9907c794bd48e6545f",
    h "96048b34c4f002ac125145a490cbc527a7d3f27c",
    h "a6b2274c40a7f633a146f460098e56c1ce8c8894",
    h "a1656883cddf2922b28ee58acab2d1dea7ce2d75",
    h "bb8a3cc77ed78acaf1a09c576e9f7fdf64e0db1f",
    h "ebfdca4202b410812cc75a0abbf7335fb18f653a",
    h "534e04270fbda725043c97bf9283a6cecb3731d0"]
  ngroups := 3
  evs := [.grp 0 4 [6, 1, 0], .look 0 2 0, .look 0 1 1, .grp 1 2 [5, 2], .look 1 1 2, .grp 2 2 [4, 3], .look 2 1 3, .look 2 0 4, .look 1 0 5, .look 0 0 6, .free 7]
  gates := [⟨false, 57⟩, ⟨false, 59⟩, ⟨false, 59⟩, ⟨false, 59⟩, ⟨false, 59⟩, ⟨false, 59⟩, ⟨false, 59⟩, ⟨false, 59⟩]
  fresh := h "02717aeee342ba3542d6f58bbcc9b0b048c03310203e842b914ec818ef43d8dff6"

/-- The bytes of the script, as `ilock.script_of` builds them. -/
def script : Bytes := h "14a9d529f9719bc74a38915d6b4ab9594b4cb494e414827ac6d6ca1f90ce8f2e50e9cfc6ed15195ea4a7143e9d24f3f142880a614d4d892c4879413280c61114d1bf6c3b43d055c409744866545d0100d8b521271430af86db7cb67d2c8d1c08320c601f4fc16a077614189e10b2ec1f06943456f0dd1b6a9a493cbd9de814259f31f5fd7f22605672cf16d26bb7e103972cc8149b5dc6cd877b79176b1187158c20622e5de77e6a1491833f0bce2f533101787a71dcde3aa3f9d0d9aa1478521c672830fc6393eae38b5ef61164c9e7758214749a0cb292f8642a79eefdbabecfe4e4b053621714c98f4df9233986c01543ac8f3321809defea9dc914c4aca88c39a796e66ed326000a6655b608778ae21450a9f84e6ebb23edf9a32ab12453c10ceb605c1214a11a2083dfdd3cd0678d85aeb3e4b04f777a822414a7580c9aa610bce8c1844ec137e6d62ea0803d5e14ed159e7f76afcb98f256c2cbd8c88484950fd5a914277462b6bb21648614e4d210ee8bf64f83c9f95914f4d60eb00f5ef258d098095efb612059bc71e049140208d100f8f0ea2bf5e0dcf0fe83ea6ac91dc0b014a8885d091a8caaa6b90d30798cea69367d96db88140e34adb24cd72e3b3cf85e5b1a9712f6c534e790142d1469af5ffd50cc0a8b347664a1abf5713d952f1487fa83d34595a20082707b0910523d2a0b8defb1140092e123ed49a36baf224e1a48d586d84cdbea0714b5036aa34317654cc139c323ddb36e920b11d5ec14d2ee21681e445429571363c837f1164aa4a1383814f752cbae2bb3bd39bb548fac5f8c507e6e0663c91449fef0577220b323cededec7b09dd55a68328b3a1441f974abee310071df2bd10bd54f822462b9b9e614949697f613fac540b4cddbb16c18668e7a9e3efc14e97fac1585ead1776920a44acfab7ea6493719c41425b564378d6e4045af52b4289f06e1d9425e534614ba84e61a6c752fd83ed36991a4645b558309ca5c148476e3967741e8d1f0de501b51632bdbb7004b6f147ea878599dad3eedc8b40f9e73e7fe82fd6c289c14755a16613d221af60f2d1ea0e3758b304b5a85501449dc2df9f735ed82b66fd2b879d8e155b35e888214f4c2dcf3989a48532f9f3e273fc6a8554985678814d5a020ae709040e4a3061222993340b1642f62e2141f5c65198e3e632b296596b2bf8d6655c030d45c14a71e28adcad7d17ff77bbbf8fe7a595afb1b831b145555e2648210f8eb3790ff3955cb338d54528f7a14f561cb3b886d59e44f1725470e926956337e033e14d3eb9a36cd91fe37728a3d59e01bfc5258c9ddc9146c3a39abb9d54f60a4cc6253031c5cb50f96701414b02244c151c7a3a84a573c979ca62dea4e55720b1473041894c70c97621e721d9e91d9a41904b1608014c9f79f8b1f35cabd8b7d8bf8870f187e6f7b64ca14ace8268e2935fc6597d10322dcc93631460c9cff14c11b251c3f54a14d999345637932faa6218e2d791413d611d8c371444521f7fd6520cd871b98395b541466a23ce4576fcba72b61c369af172bd0d80b480e14452ead4c2749289a52b0e6b32de22e4de46f6c61148e694ab37bbd9103b5156fb438becf04d1b8417f141b93ddf21718cb6384e3245d6706478dd9110085147f0356ba5928adfeca6c346a741e51e33cbce87f14bd8137bf77f054b9eed5faa7e7d679cb47e83df814996fc8b6c07dbde3018e60cfd12fed79a5ead23c1414d73964c1e32ce04aae0397a3e9b90185bedceb14c022566812c551498e2164a94faf29608fa7b90b141712629c5a864b791b71837f2e80b59be16d661214e30559a6e03d819a64e62ff9dfaa5e4070b1634214c753771677bdab07790df244398e31c5c101340314546f5b78e219af5ee6b2bc5f9559367d2dce440e14050a04a7ff6498e6bd2df8c497e23579840246b7142f79cc706300046f7dfef11402b19dc0d2ea515a145ba3ef3f415d2c93804c9baafc7a0237a62f9ace144f2cdf17990d0289afb489ae67a4a9e66c21396014a7c6ead376ad047dde098e7a84c1254ae8180a5d14b940bb8991df1c9697367765181f313b9db67f02144be549c037ddc9e808c322d6c7488785633fdc5b14423fe925bad8382ac39e77ed84dab8e1b9a55554147ed32cdea2fea8b20e84e4b5f6d15d6431113817144b6d2fc72d0749ce4caf4cf1d8ab59008d64ee5814483c8dd3b82f2617946df39b89dd4614e6ce1596148a9a040ea477f38cc80ca04cef664549998274f314f9a4db1edff777f8a3c877023c2b4e20bf3879c214f73ef4efd14a7be1d89e494b46be7bd8d20fd1c4143b5fec0862e9dca584626ed6e8caf25c7ca1813c14659396325f23bb3f98eb59ee072d9be765b220e71466f63833bbf01f3cd6f13e0e474f8ac1a874a545142c38e34b5349251c66e751f6a8b610216cec934d1429155553397146b804274478a6f159469f3286e114092f45438239bc4eb60573e73a3113c0fbcc41cd14ae724d2cf09b0d91752675a0f272b0741cd3fe2614b69af14cba4a19e80cbb0af7cc225bd29fb28028145feb25c996c92ffa633f911c8480bab675c736d414a1ab6140b58c53fe60c7ec5a4655b61f0a0c17051462527118aa6d4a311149233a0cb592958c775bf81478d04f4ab714eb936692f3615571e0397f583ece1464268f7a987659201a584e7246f401160b7b21d61430099176ec64e6c19f5ee958ef004732ce67dcd014b9a082b1363eaa079c53baa6358d6616d5d84d7f14134e9119aaa1bea5810939212e6797ae533bb728149b1e745ebaa5baf985367daf0e50f6703775489914c17d4b852422a41c8893000af61413041e54262714ebefdad92964a1ba9c5a12793d8d2fe6197c0fb014d6a9cff8676f57b0a8ad1bbd72045bfac0e977c01448d11d1b176af8b9e417fd21b1df0fcea20090e414ad20a5062dcb117dbc533c5b01768187f7ca281214d4b82faacf2d43e254614a3d0f30a702790ebce21420f138c55d9d255ec58e94f69be1fafafc23c382147795d3b93512bd76967aaeed9372f5961458683e1455469fd6391c34adc111df7d96701834aa0ba84d1418126df56362e96a7896fe7fc6fd179ad9a4a70014880fac8974c95b9d16b9cc9907c794bd48e6545f1496048b34c4f002ac125145a490cbc527a7d3f27c14a6b2274c40a7f633a146f460098e56c1ce8c889414a1656883cddf2922b28ee58acab2d1dea7ce2d7514bb8a3cc77ed78acaf1a09c576e9f7fdf64e0db1f14ebfdca4202b410812cc75a0abbf7335fb18f653a14534e04270fbda725043c97bf9283a6cecb3731d0028f007a01777a01737a6f94947a029b007aa6887a017379a9887a017579a9880286007a01787a6e94907a0295007aa6887a017879a988017f7a017b7a6e94907a0291007aa6887a017b79a9887a017d79a9887a017f79a9887a02810079a9880283007a7a02840079a9886d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d785379ad53798201398878adabadad785379ad537982013b8878adabadad785379ad537982013b8878adabadad785379ad537982013b8878adabadad785379ad537982013b8878adabadad785379ad537982013b8878adabadad785379ad537982013b8878adabadad785379ad537982013b8878adabadad2102717aeee342ba3542d6f58bbcc9b0b048c03310203e842b914ec818ef43d8dff6ac"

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

end TagFirstNear72

end Gate
