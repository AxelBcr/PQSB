/-
TagFirstNear79: the candidate with tags over groups, checked first, interleaved, given as its bytes. Written by
`gate-proof/check/tagfirst_instance.py` from the builder; do not edit by hand.

The row near79 of `research/tagfirst/levels/near.json` on the branch `tagfirst-levels` of
veilgets/test-pqsb-stuff (the lock nearest the shipped level 79), with the published spend leaving at most 2 arrangements.
Built by `ilock.script_of` through `irun.ILock` (research/tagfirst/ilock.py of commit 33dbd7b with this repository's qsb2, the files of tagfirst-import (5de2bce), read from pqai-btc-everything/implementation-app) from the public test label 'tagfirst check'.
Its secrets follow from that label: a test lock, never to be funded.

2,686 bytes, schedule `AlBllCllllf` with joins `224`, 8 positions that ask [56, 59, 59, 59, 59, 59, 59, 59] bytes,
113 commitments, 3 groups. The events are those of `ilock.events`.

`bytes_eq` and `parse_eq` are checked by Lean's kernel, which runs the model's script and the parser of
`TagFirstBytes.lean` on these bytes (`decide +kernel`, no axiom). `ok` is what `tlock_sound` asks of the schedule,
also by the kernel. `sound` is `tag_bytes_chain` for them.
-/
import GateProof.TagFirstCases

namespace Gate

namespace TagFirstNear79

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
    h "4353ac5232a2718381cd918a1646f3d55b4979de",
    h "da7704b2adf75c723d2f11883a12e57caf8c72f6",
    h "2bc21ef2dc47a30dacbc16c0354152aa2093d1a7",
    h "94a1d994fd772af9a3426ab906e8403d215132fe",
    h "ea11fe2b2f9812cd5193265ee99d74690fad9ab3",
    h "ad5d1c4f2428f87a764cae58116ab76e6c4151ab",
    h "ffdf577dab77a8cbb933662b32a1b27491ee7543",
    h "8ee08c82ac3cb94506dfc31ff9b74e683246480b",
    h "b3f37f26fb93420a375fee0ecc0c0f4d440b61f3",
    h "45cf36d0ff1b06d99279f04f215ac6859600e9de",
    h "8990e164ad08a83c2b68e0c814bde4ab78c1c8b4",
    h "15c33ee589adf886c70949d8d1281cb5920d3d46",
    h "b7d8bbeac9e86bf4fcb83c10d8e57acf6082f30d",
    h "57e28ca9cbde270771ec55bb60b676932ef0598e",
    h "8606770ca225a7b62d3733827dc5c6f7d7626103",
    h "af7f3d0c9acf89af1e6365dc86ded1f73c4930ea",
    h "339956e96ae306c8421c6b78144404098e7e3370",
    h "d4b5013c4aa1f16e27c9580e7a5ee8be35940809",
    h "20f6f699175fd469a07cc184c5dbdc106c161667",
    h "1fbe86bdfba7b83d129589cd2d6f4c0aa7e35583",
    h "f6023b0ca51997b55857ea28660f169b3dcc593d",
    h "7004eb3c927570e8a8eae49344af33b225e872a8",
    h "a00ee15aab8e2ca19681bff4b27216608880bae0",
    h "9926ddd1b028c33bdf84cc28fb67a6009553ebaa",
    h "deb09ba542b0a0f9ff2e30225bb7549543af2972",
    h "13d6af30cb14537784ba49de9704c87596f83f05",
    h "310c33a8ecb224a646db53d52a328ca580d25bdd",
    h "ed6f73949f0b240c35f69232465cab5ca50fa09a",
    h "e373cec3e5397dcd3062cd648f9a109a76d98ac3",
    h "7f21573c723668726777b55eed0f6f92b8a40916",
    h "f62162f54cc7ea7a9ae3e2406e3ff0e0ec7cf117",
    h "c7a9ac0a7a42820cdd5bb93f77418c1284c12407",
    h "cca8e66f08d888f937bed3f4e673c60675fde1c8",
    h "290b36058fd7de02cf9ca2cedfdb841d206d6833",
    h "e2c2564bc44e7b88a936ea2ee83bfb0b2bb19f9f",
    h "0e493a903c246ad2bb4e7374fcb9fc9ce5cff989",
    h "0c5739b9a925b2fe02f2d65253e7efe5034b95d0",
    h "779e86952fcf0a282eac79faa4e0c9d19426c305",
    h "b02a57cdfc4a9497dc968885f1b297c51c67c42d",
    h "1dd30b7273c228fd65096ed066050a18fd5ef7b2",
    h "288ba80cb7ec810d392ce36822b668e4e553373b",
    h "932d8006357aed08589f0d6916bf82846821c67f",
    h "6a75aef928a62118739ab819fb930c11ece96fc9",
    h "f3a31dd8fdb9613f0c8535e1b73f7f1cc745b741",
    h "22c0fe2c593644bd0dfce40003c5d7573c520721",
    h "5081bf00d5e97f1542590ee91528b28900844247",
    h "fc0242760bd1d818ad9385539c5a2bef09806c2a",
    h "af9282697b0fe041a6c451f79e88cb0e3af8907c",
    h "a25186a1ec70eed3a6bc42499960c7576558b9de",
    h "9903e632087d0e05d591f7479f7f3ae23267d183",
    h "c2406d3b769c0558d5757c230a7a33ecbabf5587",
    h "7d36119d27b10a20c851ec4b539824c9e411123f",
    h "882060aa347eb630104d0d2a85349cd587fd9498",
    h "908f1a93448e8cda6f38c3ee6ad89b4af28b7122",
    h "d72b8d1d3dbd261e9b610ad1603c65909ac3ceb9",
    h "a2426436a8a8fd081610a35e8b087545acf34220",
    h "fc503dc26537d135c273adb433052f7547d436f1",
    h "0552af88e9c876bb6eeba47bb29db15b1a2e0a99",
    h "7df3d93428fd47d5c760b32cc3ffd0581744b5c5",
    h "fa0e957ee52bc89cebd5b0df35fad60b48c75e52",
    h "623b994b111ab583dd0ec06ffee1608193aaf683",
    h "c27c3aced78f882e5a7bbe619ff96a7299d170d6",
    h "bb85923062ef358c6cb239974524e4cf8c248623",
    h "6a90f009c407536b7f5d0554a1bfb32cfb2851f8",
    h "81a5cc4fa4daa4798c6d6f0402f890974524bd50",
    h "bc56bfa46c800df4d3fa286e15844c0af9903666",
    h "9410e847a7afeef27bacbca90c1b0dadb872acd5",
    h "f301c1832184df9978be6eb751a6506820f24c88",
    h "9ae4930ed48847792facd7fcd051e67d388d015a",
    h "59bfcf381fea952fa5592b44f6026c59272d335f",
    h "2e3fbc2d76f6d5ea8f4c110bea61db5425c583db",
    h "01b84cad091668e3b09e756ebf8beca5eaa96215",
    h "a8d7bd56ebb9f38afe4e393ff4067f24a79d2342",
    h "fe13880b51ec1fbb6a2a223fd79a472c9f7ff197",
    h "b3d84c5b46660050bb0c96e66f1cf331ccc69075",
    h "db8ee42ef145094d5c82b2e7b394cd3174927cf9",
    h "9057e77ceaf1f5a4260019cff87f1f45866a9d2c",
    h "0a2fcfa2760a46e8bc8dbed1ac5de0ad437d04f5",
    h "124aac800ffdfb5da1d2b7f735021d946e520b17",
    h "f2e05fbd0a190e7a4866493fa485897299297721",
    h "4ef05c9164d86d909267dfefc303e9f8c809eb5f",
    h "bbf296cd9c85b2990336d9d6d6c0fdd82a0147d9",
    h "6661d14bbb7b8528ca9b97436a69dcd8ae5e36eb",
    h "3c5c2c215fcac24b0e32e73e7d4f8daca34991e3",
    h "d12cbf00a98f63c4be419c7d3a87f5d9b78a158f",
    h "b0b16e0a80df3efad94584d95f956e7bd3eaa704",
    h "18134aabb5f3cf386d271972c6ba2c3f776f3ddd",
    h "e4e7d0a2d74ef37cfc6f1cce1fd7b4a5fd78efd7",
    h "155e79153f5cca29e700348ec89f72868701bdfa",
    h "d180cd0863b73caf361d79edf8267b1333d0df42",
    h "52884a99d81dd3d3e31d2c1dbaa9055b89548a90",
    h "fd41c29a3b4cc4769f5b6d5e0fe2accd896d8456",
    h "a30da8cbdafd74d6cbd3d67d74f8f10132a5dc4c",
    h "b0ce6f77da34408484aa151eaf24472a53e44173",
    h "d56d949631b9c2ed293c1885f3534bb7a8b5e11f",
    h "f31b9c93cb49d349daacbc1ac904d49add9f912a",
    h "d6cc2b367623496555eeec2c840d246542d50f08",
    h "7d5852a63662f94e7c10f91f48457d3ab52622bd",
    h "0fa22dce4cbc76cd7f638a65d6fd49a14649d8f8",
    h "4ad69f0dea092380adcf430e3950725528021eba",
    h "1622c73a1135bab29b2979449c9fa55b7f32d03d",
    h "cd100920860d7347ce13521239d4778555c47a95",
    h "c726ad01ef3e43c174eea08cc22de40995956a3d",
    h "2d2c9889cf6eebe5fc4c86d43465a86303e4c1af",
    h "b2110790b56fa8a086272fedddd0bf8287c38f29",
    h "7e769b2cb422920ce0d99c15e959d2ed526ecdac",
    h "6fb6cf6b64a843dbd5af22b7aa8600d3cf064ce0",
    h "79a0ed2f00dc2b0f0edcbf3be753c863d7b3931c",
    h "ab841ae4d61c671c790c876bb251f76fcef61f14",
    h "6d6eaae1f9d69e627333bd3f164427079e3c856a",
    h "7377f2e620f3ddfeb64f2f1b81268c3b3138287c",
    h "bb37cf194fbd29222adff1f648fdb2a34aea4f7f",
    h "c6020698df15a05c1458da82e9a60a074671f37f"]
  ngroups := 3
  evs := [.grp 0 2 [6, 0], .look 0 1 0, .grp 1 2 [2, 1], .look 1 1 1, .look 1 0 2, .grp 2 4 [5, 4, 3], .look 2 2 3, .look 2 1 4, .look 2 0 5, .look 0 0 6, .free 7]
  gates := [⟨false, 56⟩, ⟨false, 59⟩, ⟨false, 59⟩, ⟨false, 59⟩, ⟨false, 59⟩, ⟨false, 59⟩, ⟨false, 59⟩, ⟨false, 59⟩]
  fresh := h "03dd573200ce9bf89442f346c0182b34e092970f48017ac1fd2079fdd7902aa1c4"

/-- The bytes of the script, as `ilock.script_of` builds them. -/
def script : Bytes := h "144353ac5232a2718381cd918a1646f3d55b4979de14da7704b2adf75c723d2f11883a12e57caf8c72f6142bc21ef2dc47a30dacbc16c0354152aa2093d1a71494a1d994fd772af9a3426ab906e8403d215132fe14ea11fe2b2f9812cd5193265ee99d74690fad9ab314ad5d1c4f2428f87a764cae58116ab76e6c4151ab14ffdf577dab77a8cbb933662b32a1b27491ee7543148ee08c82ac3cb94506dfc31ff9b74e683246480b14b3f37f26fb93420a375fee0ecc0c0f4d440b61f31445cf36d0ff1b06d99279f04f215ac6859600e9de148990e164ad08a83c2b68e0c814bde4ab78c1c8b41415c33ee589adf886c70949d8d1281cb5920d3d4614b7d8bbeac9e86bf4fcb83c10d8e57acf6082f30d1457e28ca9cbde270771ec55bb60b676932ef0598e148606770ca225a7b62d3733827dc5c6f7d762610314af7f3d0c9acf89af1e6365dc86ded1f73c4930ea14339956e96ae306c8421c6b78144404098e7e337014d4b5013c4aa1f16e27c9580e7a5ee8be359408091420f6f699175fd469a07cc184c5dbdc106c161667141fbe86bdfba7b83d129589cd2d6f4c0aa7e3558314f6023b0ca51997b55857ea28660f169b3dcc593d147004eb3c927570e8a8eae49344af33b225e872a814a00ee15aab8e2ca19681bff4b27216608880bae0149926ddd1b028c33bdf84cc28fb67a6009553ebaa14deb09ba542b0a0f9ff2e30225bb7549543af29721413d6af30cb14537784ba49de9704c87596f83f0514310c33a8ecb224a646db53d52a328ca580d25bdd14ed6f73949f0b240c35f69232465cab5ca50fa09a14e373cec3e5397dcd3062cd648f9a109a76d98ac3147f21573c723668726777b55eed0f6f92b8a4091614f62162f54cc7ea7a9ae3e2406e3ff0e0ec7cf11714c7a9ac0a7a42820cdd5bb93f77418c1284c1240714cca8e66f08d888f937bed3f4e673c60675fde1c814290b36058fd7de02cf9ca2cedfdb841d206d683314e2c2564bc44e7b88a936ea2ee83bfb0b2bb19f9f140e493a903c246ad2bb4e7374fcb9fc9ce5cff989140c5739b9a925b2fe02f2d65253e7efe5034b95d014779e86952fcf0a282eac79faa4e0c9d19426c30514b02a57cdfc4a9497dc968885f1b297c51c67c42d141dd30b7273c228fd65096ed066050a18fd5ef7b214288ba80cb7ec810d392ce36822b668e4e553373b14932d8006357aed08589f0d6916bf82846821c67f146a75aef928a62118739ab819fb930c11ece96fc914f3a31dd8fdb9613f0c8535e1b73f7f1cc745b7411422c0fe2c593644bd0dfce40003c5d7573c520721145081bf00d5e97f1542590ee91528b2890084424714fc0242760bd1d818ad9385539c5a2bef09806c2a14af9282697b0fe041a6c451f79e88cb0e3af8907c14a25186a1ec70eed3a6bc42499960c7576558b9de149903e632087d0e05d591f7479f7f3ae23267d18314c2406d3b769c0558d5757c230a7a33ecbabf5587147d36119d27b10a20c851ec4b539824c9e411123f14882060aa347eb630104d0d2a85349cd587fd949814908f1a93448e8cda6f38c3ee6ad89b4af28b712214d72b8d1d3dbd261e9b610ad1603c65909ac3ceb914a2426436a8a8fd081610a35e8b087545acf3422014fc503dc26537d135c273adb433052f7547d436f1140552af88e9c876bb6eeba47bb29db15b1a2e0a99147df3d93428fd47d5c760b32cc3ffd0581744b5c514fa0e957ee52bc89cebd5b0df35fad60b48c75e5214623b994b111ab583dd0ec06ffee1608193aaf68314c27c3aced78f882e5a7bbe619ff96a7299d170d614bb85923062ef358c6cb239974524e4cf8c248623146a90f009c407536b7f5d0554a1bfb32cfb2851f81481a5cc4fa4daa4798c6d6f0402f890974524bd5014bc56bfa46c800df4d3fa286e15844c0af9903666149410e847a7afeef27bacbca90c1b0dadb872acd514f301c1832184df9978be6eb751a6506820f24c88149ae4930ed48847792facd7fcd051e67d388d015a1459bfcf381fea952fa5592b44f6026c59272d335f142e3fbc2d76f6d5ea8f4c110bea61db5425c583db1401b84cad091668e3b09e756ebf8beca5eaa9621514a8d7bd56ebb9f38afe4e393ff4067f24a79d234214fe13880b51ec1fbb6a2a223fd79a472c9f7ff19714b3d84c5b46660050bb0c96e66f1cf331ccc6907514db8ee42ef145094d5c82b2e7b394cd3174927cf9149057e77ceaf1f5a4260019cff87f1f45866a9d2c140a2fcfa2760a46e8bc8dbed1ac5de0ad437d04f514124aac800ffdfb5da1d2b7f735021d946e520b1714f2e05fbd0a190e7a4866493fa485897299297721144ef05c9164d86d909267dfefc303e9f8c809eb5f14bbf296cd9c85b2990336d9d6d6c0fdd82a0147d9146661d14bbb7b8528ca9b97436a69dcd8ae5e36eb143c5c2c215fcac24b0e32e73e7d4f8daca34991e314d12cbf00a98f63c4be419c7d3a87f5d9b78a158f14b0b16e0a80df3efad94584d95f956e7bd3eaa7041418134aabb5f3cf386d271972c6ba2c3f776f3ddd14e4e7d0a2d74ef37cfc6f1cce1fd7b4a5fd78efd714155e79153f5cca29e700348ec89f72868701bdfa14d180cd0863b73caf361d79edf8267b1333d0df421452884a99d81dd3d3e31d2c1dbaa9055b89548a9014fd41c29a3b4cc4769f5b6d5e0fe2accd896d845614a30da8cbdafd74d6cbd3d67d74f8f10132a5dc4c14b0ce6f77da34408484aa151eaf24472a53e4417314d56d949631b9c2ed293c1885f3534bb7a8b5e11f14f31b9c93cb49d349daacbc1ac904d49add9f912a14d6cc2b367623496555eeec2c840d246542d50f08147d5852a63662f94e7c10f91f48457d3ab52622bd140fa22dce4cbc76cd7f638a65d6fd49a14649d8f8144ad69f0dea092380adcf430e3950725528021eba141622c73a1135bab29b2979449c9fa55b7f32d03d14cd100920860d7347ce13521239d4778555c47a9514c726ad01ef3e43c174eea08cc22de40995956a3d142d2c9889cf6eebe5fc4c86d43465a86303e4c1af14b2110790b56fa8a086272fedddd0bf8287c38f29147e769b2cb422920ce0d99c15e959d2ed526ecdac146fb6cf6b64a843dbd5af22b7aa8600d3cf064ce01479a0ed2f00dc2b0f0edcbf3be753c863d7b3931c14ab841ae4d61c671c790c876bb251f76fcef61f14146d6eaae1f9d69e627333bd3f164427079e3c856a147377f2e620f3ddfeb64f2f1b81268c3b3138287c14bb37cf194fbd29222adff1f648fdb2a34aea4f7f14c6020698df15a05c1458da82e9a60a074671f37f028f007a01727a6e94907a029b007aa6887a017279a98801797a01757a6e94907a0297007aa6887a017579a9887a017779a9880283007a017f7a017b7a6f94947a0291007aa6887a017b79a9887a017d79a9887a017f79a9887a02810079a9880283007a7a02840079a9886d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d785379ad53798201388878adabadad785379ad537982013b8878adabadad785379ad537982013b8878adabadad785379ad537982013b8878adabadad785379ad537982013b8878adabadad785379ad537982013b8878adabadad785379ad537982013b8878adabadad785379ad537982013b8878adabadad2103dd573200ce9bf89442f346c0182b34e092970f48017ac1fd2079fdd7902aa1c4ac"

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

end TagFirstNear79

end Gate
