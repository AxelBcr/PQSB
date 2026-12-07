/-
TagFirstLevel77: the candidate with tags over groups, checked first, interleaved, given as its bytes. Written by
`gate-proof/check/tagfirst_instance.py` from the builder; do not edit by hand.

The row of target 77 of `research/tagfirst/levels/levels.json` on the branch `tagfirst-levels` of
veilgets/test-pqsb-stuff, with the published spend leaving at most 2 arrangements.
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

namespace TagFirstLevel77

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
    h "167acf8c2e54068c97367e28a6afec1079e25d41",
    h "2eb073d2895e5c1d1de1d4c7457bca53c719ff8a",
    h "3c5ce50ccf63720a93ff7e7e6cae843ebf351738",
    h "d2192b2b1bae3053f2ea2cc5354cb750940443b4",
    h "8f0c3b82690803592d72c8d3f4dc7be33807d343",
    h "565a309154956234f194f4031285e66bf15b88ac",
    h "ed2bad01c28433bef40caa7cfad4b32f5fb837c1",
    h "d11673e363c98d6f86f35faceb3289ccc2d7c3d2",
    h "7c13901acd173231dc6f3bc239830699d22b3414",
    h "d378e6b86da62189c3ec9cc9a6340b9c146a557b",
    h "4d86397ea468d850538238bb4c1fb4502ebbcc09",
    h "0f2ade7d5142a44701a08f5d9cc6810668160ffe",
    h "fdf293e58ddde667a9b06a224b2e3c154858efcf",
    h "65996f01bdfc4c45946e97e26ed38e8ca822440c",
    h "f5edd42823d9acf21198c7ace46e9018a2836321",
    h "560a397a1d0ca2df885585351a64c2ec2d7ce318",
    h "09d7eb7126e7ee9d3b6c945b3b8bc1da0749afdc",
    h "e510d98a17e428f6a5ad6212a61717cd4adff00f",
    h "96fd339a1d776a5cafa90dceb0eff0e7956e2439",
    h "e9fa11aef2d2ec38202b6429afaaae28bd88a942",
    h "989278683995a61489ad04cbc1a7fcc2a9026d1f",
    h "346fd4ee5841bfe2ddc5034fb7c8f517a10fc097",
    h "c97c5af2dc4922c331d0a29463237f78969b26b5",
    h "d2333263b3abe099252dd04f330c6b276a550a19",
    h "3cc028943f95e9b9c8fc88f71b41d77544b94a2a",
    h "3095cb314c7b90b5336204f5c91fd2437f831eba",
    h "0f78bbf210473b5820b296fa108beb621e7edc7f",
    h "d699eb4f6e2272aa73a3a9a0f5e5afc249c6fa7b",
    h "bcec78b1a6b12024a5916de40c4e9e167226e0be",
    h "faf9d97fd3103a203b94b600a0e81fb30d88c9b2",
    h "4317b43cd76db3dab9e8d6943c61fc48b8574869",
    h "c1fa760e2dcffa41f31ac78713c0f89b663ceaf6",
    h "c750acdb5505be84ce294258b2e0fa52b7320b62",
    h "44b7241213bf611b44260cc66cfe04b5bacf8c9c",
    h "10d3928325269e503967f2cba40723f0b2593603",
    h "2ff5170094b44d633ac15624945a5638ef23c154",
    h "ef627f2aef67b5bb1688747505967b5973a00145",
    h "ebcb56490a4af19d5665f876d7a9b09f407c0e52",
    h "30fe0fb3b1ff67294634c8aedf666e34d6e3e3a8",
    h "3706cf97b0c2136246a7da96c33382b23fd49f1f",
    h "7d7da6b71d0e4d84b6ebf6d0a5391709bbc13754",
    h "6b270f13ab17fc363b1fc41b8a7fe7e04fae5a3e",
    h "5c10d5d3431f58f74d161e7e7917962a71ee25b8",
    h "17d44a18cfb4f481756defc18e756ae6a058e393",
    h "be017f6098692dcb68b51b7aa975d6b4836e4887",
    h "bcf05406a92d2c46134cf418464f09e9bd8ef2ff",
    h "6f3279ab01ce0aec5f56f41b4b015ad41d5b9a1f",
    h "1e08cd0f4ac5095c17b53bec4b29e8f22d7185b7",
    h "a156b9ca0f7cfc5a8fd80ee3c721ecb6b56604c1",
    h "ba368f47c8cd1103ab5335cc8cf2e09da4901dd3",
    h "91b567e95fd38a4af2854c97ff27b0ea9445f6c7",
    h "35e222695ec93780a0e81bae29198366db1a7b7e",
    h "5cb4932b8611ff7b37a8fe3a3432c2931717d3e0",
    h "665f8b1f09d1b4dad77814eeb9281fb6df348b1d",
    h "a2f7a4ee28abf775be716927f7d51963e2b01e44",
    h "76e519ac3946132997c7791de86b82a3f2ef24e0",
    h "79055799034376526174adf46d2ef41cc7c7f6e9",
    h "c6a4277b43e9c94db0c1c5040ac950d74ca55b70",
    h "4c499b59afb56ac53064e5146bbcd3e74fdb417a",
    h "aef65b95ff3ff03245dac2562fbf891406e9e252",
    h "eee56ce3db5416fe24df9a61c2be5b5ea678cdb9",
    h "04a5799130c5325a90279c59a2d3226f2d7a56fe",
    h "f73a72797785fc1a96b9565fde0e08c321bc2725",
    h "d2b6d60f7d6bebd20512b98f82b42cc48098eccb",
    h "bfb7651965f37f3d5da1f380e4f9187e6b4488c5",
    h "a61e3c57ef727611063b8f55da909bb5ee0b4dd8",
    h "079051c70b5e3512e243dc6862724a72d7d56a2f",
    h "b0b64bf7c5b7ec8c4db37895fa8ef46fe3d88dc7",
    h "aac1a25066800d09921a380f0773c613708f22cb",
    h "4a35a455f79b38dc674c820ad3dcd0c98a5d11d1",
    h "629e5203bff30765043a44bb7895b4996bef5a81",
    h "a9987c5ecba21d9b3050f0bfbd8b3bde66369350",
    h "9f8d65011c25a3a6d9c9dbddbbe3c9da502c59e9",
    h "4f2518fcf8c0ab976f6e0814113fb442babd56c4",
    h "698681fc9ce6b68cd97bff97f5c0ac623c489382",
    h "1bf82f9b34fd313c4d946ab42c69d2ac45e30895",
    h "027f26572718dde2b5313b3e6d68dfa9c9aee9cc",
    h "d42415a4f288b10b17ef24fb1ca389a505108fb8",
    h "44341ea4d0c03de91cd84ecca09b040c0a60d700",
    h "242946287fbc1228eafd06bdcc3e87efa3c2e08d",
    h "6d35608fc64e7f1d10959ec3d8b9cff6546ebfd0",
    h "8f4d4cc7dd72b32b6e22dec74631bea3e41e5568"]
  ngroups := 3
  evs := [.grp 0 4 [7, 1, 0], .look 0 2 0, .look 0 1 1, .grp 1 2 [6, 2], .look 1 1 2, .grp 2 4 [5, 4, 3], .look 2 2 3, .look 2 1 4, .look 2 0 5, .look 1 0 6, .look 0 0 7, .free 8]
  gates := [⟨false, 57⟩, ⟨false, 59⟩, ⟨false, 59⟩, ⟨false, 59⟩, ⟨false, 59⟩, ⟨false, 59⟩, ⟨false, 59⟩, ⟨false, 59⟩, ⟨false, 59⟩]
  fresh := h "02fcf5eefbfe49fd1aec5b842f8a52c4806636ab0a3ee09ab0d1edc0a5b500ced5"

/-- The bytes of the script, as `ilock.script_of` builds them. -/
def script : Bytes := h "14167acf8c2e54068c97367e28a6afec1079e25d41142eb073d2895e5c1d1de1d4c7457bca53c719ff8a143c5ce50ccf63720a93ff7e7e6cae843ebf35173814d2192b2b1bae3053f2ea2cc5354cb750940443b4148f0c3b82690803592d72c8d3f4dc7be33807d34314565a309154956234f194f4031285e66bf15b88ac14ed2bad01c28433bef40caa7cfad4b32f5fb837c114d11673e363c98d6f86f35faceb3289ccc2d7c3d2147c13901acd173231dc6f3bc239830699d22b341414d378e6b86da62189c3ec9cc9a6340b9c146a557b144d86397ea468d850538238bb4c1fb4502ebbcc09140f2ade7d5142a44701a08f5d9cc6810668160ffe14fdf293e58ddde667a9b06a224b2e3c154858efcf1465996f01bdfc4c45946e97e26ed38e8ca822440c14f5edd42823d9acf21198c7ace46e9018a283632114560a397a1d0ca2df885585351a64c2ec2d7ce3181409d7eb7126e7ee9d3b6c945b3b8bc1da0749afdc14e510d98a17e428f6a5ad6212a61717cd4adff00f1496fd339a1d776a5cafa90dceb0eff0e7956e243914e9fa11aef2d2ec38202b6429afaaae28bd88a94214989278683995a61489ad04cbc1a7fcc2a9026d1f14346fd4ee5841bfe2ddc5034fb7c8f517a10fc09714c97c5af2dc4922c331d0a29463237f78969b26b514d2333263b3abe099252dd04f330c6b276a550a19143cc028943f95e9b9c8fc88f71b41d77544b94a2a143095cb314c7b90b5336204f5c91fd2437f831eba140f78bbf210473b5820b296fa108beb621e7edc7f14d699eb4f6e2272aa73a3a9a0f5e5afc249c6fa7b14bcec78b1a6b12024a5916de40c4e9e167226e0be14faf9d97fd3103a203b94b600a0e81fb30d88c9b2144317b43cd76db3dab9e8d6943c61fc48b857486914c1fa760e2dcffa41f31ac78713c0f89b663ceaf614c750acdb5505be84ce294258b2e0fa52b7320b621444b7241213bf611b44260cc66cfe04b5bacf8c9c1410d3928325269e503967f2cba40723f0b2593603142ff5170094b44d633ac15624945a5638ef23c15414ef627f2aef67b5bb1688747505967b5973a0014514ebcb56490a4af19d5665f876d7a9b09f407c0e521430fe0fb3b1ff67294634c8aedf666e34d6e3e3a8143706cf97b0c2136246a7da96c33382b23fd49f1f147d7da6b71d0e4d84b6ebf6d0a5391709bbc13754146b270f13ab17fc363b1fc41b8a7fe7e04fae5a3e145c10d5d3431f58f74d161e7e7917962a71ee25b81417d44a18cfb4f481756defc18e756ae6a058e39314be017f6098692dcb68b51b7aa975d6b4836e488714bcf05406a92d2c46134cf418464f09e9bd8ef2ff146f3279ab01ce0aec5f56f41b4b015ad41d5b9a1f141e08cd0f4ac5095c17b53bec4b29e8f22d7185b714a156b9ca0f7cfc5a8fd80ee3c721ecb6b56604c114ba368f47c8cd1103ab5335cc8cf2e09da4901dd31491b567e95fd38a4af2854c97ff27b0ea9445f6c71435e222695ec93780a0e81bae29198366db1a7b7e145cb4932b8611ff7b37a8fe3a3432c2931717d3e014665f8b1f09d1b4dad77814eeb9281fb6df348b1d14a2f7a4ee28abf775be716927f7d51963e2b01e441476e519ac3946132997c7791de86b82a3f2ef24e01479055799034376526174adf46d2ef41cc7c7f6e914c6a4277b43e9c94db0c1c5040ac950d74ca55b70144c499b59afb56ac53064e5146bbcd3e74fdb417a14aef65b95ff3ff03245dac2562fbf891406e9e25214eee56ce3db5416fe24df9a61c2be5b5ea678cdb91404a5799130c5325a90279c59a2d3226f2d7a56fe14f73a72797785fc1a96b9565fde0e08c321bc272514d2b6d60f7d6bebd20512b98f82b42cc48098eccb14bfb7651965f37f3d5da1f380e4f9187e6b4488c514a61e3c57ef727611063b8f55da909bb5ee0b4dd814079051c70b5e3512e243dc6862724a72d7d56a2f14b0b64bf7c5b7ec8c4db37895fa8ef46fe3d88dc714aac1a25066800d09921a380f0773c613708f22cb144a35a455f79b38dc674c820ad3dcd0c98a5d11d114629e5203bff30765043a44bb7895b4996bef5a8114a9987c5ecba21d9b3050f0bfbd8b3bde66369350149f8d65011c25a3a6d9c9dbddbbe3c9da502c59e9144f2518fcf8c0ab976f6e0814113fb442babd56c414698681fc9ce6b68cd97bff97f5c0ac623c489382141bf82f9b34fd313c4d946ab42c69d2ac45e3089514027f26572718dde2b5313b3e6d68dfa9c9aee9cc14d42415a4f288b10b17ef24fb1ca389a505108fb81444341ea4d0c03de91cd84ecca09b040c0a60d70014242946287fbc1228eafd06bdcc3e87efa3c2e08d146d35608fc64e7f1d10959ec3d8b9cff6546ebfd0148f4d4cc7dd72b32b6e22dec74631bea3e41e556801757a01587a01547a6f94947a0281007aa6887a015479a9887a015679a988016c7a01597a6e94907a017b7aa6887a015979a98801657a01617a015d7a6f94947a01777aa6887a015d79a9887a015f79a9887a016179a9887a016379a9887a016579a98801677a7a016879a9886d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d785379ad53798201398878adabadad785379ad537982013b8878adabadad785379ad537982013b8878adabadad785379ad537982013b8878adabadad785379ad537982013b8878adabadad785379ad537982013b8878adabadad785379ad537982013b8878adabadad785379ad537982013b8878adabadad785379ad537982013b8878adabadad2102fcf5eefbfe49fd1aec5b842f8a52c4806636ab0a3ee09ab0d1edc0a5b500ced5ac"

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

end TagFirstLevel77

end Gate
