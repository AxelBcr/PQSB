/-
PinLevel64: the P2WSH lock with pins, given as its bytes. Written by `gate-proof/check/chain_instance.py`
from the bytes alone; do not edit by hand.

Level 64 of the PQSB repository, `PinLock.generate((58, 59, 59, 59, 59, 59, 59, 59, 59), 79, 4)` of
`qsb2/p2wsh_pins.py`, branch `pqai-btc-pins` at commit 36660a8; it is not in `LEVELS`. Built by
`script_of(coms, pub, limits, k)` from the public test label 'p2wsh pins check'. Its
secrets follow from that label: a test lock, never to be funded.

1,985 bytes, 9 gates that ask [58, 59, 59, 59, 59, 59, 59, 59, 59] bytes, 79 commitments, pins at the first 4
positions, no clamp, no separator between gates (the chain).

`bytes_eq` and `parse_eq` are checked by Lean's kernel, which runs the model's script and the
parser of `PinsBytes.lean` on these bytes (`decide +kernel`, no axiom). `sound` is
`pin_bytes_chain` for them.
-/
import GateProof.PinsBytes

namespace Gate

namespace PinLevel64

/-- A hex digit, lower case. -/
def hd (c : Char) : ℕ := if c.toNat ≤ 57 then c.toNat - 48 else c.toNat - 87

/-- Bytes from hex digits, two at a time. -/
def hx : List Char → Bytes
  | a :: b :: rest => UInt8.ofNat (hd a * 16 + hd b) :: hx rest
  | _ => []

def h (s : String) : Bytes := hx s.toList

/-- The lock, as read from the bytes. -/
def lock : PinLock where
  pool := [
    h "50b0e488d4fa44441e3e4cedfb008b6e0b473d62",
    h "4bd0c2549720ecb3bca01f11b0e7b14b4eedd671",
    h "12059ba14d97f2b7f03bc5fc0ab63b5d478c52b9",
    h "04c26dfe6d820461ef2a866f2e61b4d2083aec39",
    h "8ed51e84ff6e66ad43aac8ed7c8e5a5c9146cfd0",
    h "d1187eda33eb26e74081de6aeeeede9fa6c7b95c",
    h "a362f18e4cd4bcbc48d433fe13a9c4d30b5c5591",
    h "47030b25d5b87de062dde4b3feb21643c211f501",
    h "a25a17ee65d405590a120bb79279ef8a6124e4ac",
    h "fac29e6dc404373c51438b3529f51fbc3e549ab1",
    h "d81780582f17a5e1434270dcb796c912b55f2456",
    h "8a437e5ffb986e659b409ef78e86d1ed2bd79b7c",
    h "9dd6c72853d22e0f3ff77898c3e2580d262ce446",
    h "d58b4ffab5cce48224f48a8cdaa47cc2cdf8d1fa",
    h "35b9230a6cb6b862ba2cc90e1be18588bb35fb7c",
    h "8415d9b1095ca505fcaf0cde9cf011c15b9a7e5e",
    h "f215fa4c29d7b10f5437663c97e645095e8e12cf",
    h "d152a780a1e80ccc55699e620e9b8e121bdde507",
    h "04e3e3eb30ed3347290d1644b718936385e7ef15",
    h "26b6fbdfbb5af0b884c0847b8893814d2f874d4a",
    h "3edd554f71f4fc171aff98beff542c7f17e15c8a",
    h "16cf24f6e18bdadbc5542c8fcae8813292f29114",
    h "89d188acb70b19e7696e792c02b03e37f05ff5be",
    h "f0e44a964799c984afadec9a78fb6a1879044e03",
    h "7cd6afff29f1cdd78235a0cebba8764849285ebd",
    h "d2f04179e04048d92cee600d018f994964a8f3c7",
    h "ebedd4385a3ef46b5bf26352de5dc0196bdab832",
    h "ab30641e72b38f2bb59cf94101f3c28ed214b037",
    h "9a5216cc87b206b8ef20c63e82ff50b8c2aad9ed",
    h "df9deaf81110330da9430c9920527cd45004d0e1",
    h "149bb88aa8cd8ece97bcb53283568fea3a0b1591",
    h "72ca7cbaeb9b09caccb4cb71f7224483449909b3",
    h "9436da7cb947608a5f2dd18e8a656230059c4567",
    h "e7b7fc1aaaad5976a9f4d0d66f8be9d42fe3751d",
    h "cea4d39309a01007dc83ecb875bb779a2f0f99fc",
    h "3f253020526c368d2bc5c2a6627a81b11fcfc5fe",
    h "d7d1bb31709d3c15419315e3cb583209b6cda070",
    h "38a0d47979f7ce9c44b3188cf5d6e06b46c2d3d8",
    h "a2ee75ee39c7b8d31dfceaf574d338822b29330a",
    h "81b7d8c1533d885bc1a4c80bab3cdb05f1c61bd3",
    h "765a395089987d98231bd83ba544c218bed4c3d9",
    h "3515234b94c55b2751f8a84559232093ac2abb1d",
    h "01f8cde27fa85b708fceff30491071201ac1777d",
    h "85ddb3b467e4914774b5dff5621b87d4e79ce7b7",
    h "7a021db279954bdb266c39d8cf435b922851dac9",
    h "ae00030a6e66bfae174b4207e9e062c86a4e8c93",
    h "181f1c6800e36c1ce8ae6c03ae2802b5f9e79f34",
    h "151578845d57c90765e3028582fc73baf20b526d",
    h "889338814c21117bc02879109e110c72692d1c1f",
    h "880d57b591e1868100422cea20a5f6dcdbc039a1",
    h "1d4e97b2171f0d911f40c7b943627a88b1a04c71",
    h "9592c4d7961232d21a45b8d0bedaf87285148c7d",
    h "4e4d6d6282cb61c0b27dc40512fd2704d359728f",
    h "7a6b9da43e3ae6dc43934b0937588a775d5fd7fc",
    h "d42f42459ce9c99ae8eaf183f73f74c42e6b5d2e",
    h "46b4d309887a772662558ac7143373da784084fd",
    h "9bfee05b90292af8efc9647d7b784d763e0dfb7b",
    h "5e11910707980288ae9f58040bc0b68518afdd46",
    h "4ee7c54934f320b1ee79a636263d05a97a51ef2e",
    h "497a161c46b91d82386fcf94d996838e379ae3d5",
    h "4e718dba7e79b4e7fd0ac6d6519f1d90c337e8ba",
    h "b1e0d55e6efa95d929173e8c33bfe464220451a0",
    h "9da282f2aefab76a4c29848b26ef66d223feaefe",
    h "74f4da909e6d173f61951123aa329231d2eddbc8",
    h "4d8cff395957b1fa303b19d0efe26a2c29b05b4d",
    h "6e9f626667939115cb6f5a26f030d73dbc301dc2",
    h "bc7a6b26fa740b918c647b454bb691b300f1bb74",
    h "a49d96cd71dcfe42ff8e40d65e331c49dfef9bfe",
    h "fca99cc6d1cb393febf9f7e2951e9a8fdfe45f1e",
    h "aab83d40626417145625a34a4db380d288232d96",
    h "5c7506d7fb5f6ccca5e29dafa5396b6603500ce6",
    h "c1f05c4e051f0c7b713aa419d4d7a24656399970",
    h "e4362ac013aded934b3543c01264e2aa79f640cc",
    h "2b8ed54d5e471ba3b34e18a60c51f41975fdb805",
    h "0b2789d2ca474665a3b0747a5809222832be0078",
    h "f5b3f73f185a7e3a1defbca2c2f30f6d5207aece",
    h "d0883db45b99ac03f3c91370612b7be70c61fdb9",
    h "e2f1f846ad7b2de1d74f9623121d956036a4cb15",
    h "ed8e0a7fd5e0f5f26183cc8fdbd6b4b9b875141d"]
  k := 4
  gates := [⟨false, 58⟩, ⟨false, 59⟩, ⟨false, 59⟩, ⟨false, 59⟩, ⟨false, 59⟩, ⟨false, 59⟩, ⟨false, 59⟩, ⟨false, 59⟩, ⟨false, 59⟩]
  fresh := h "023117b1f0748f66bd3044966e6670d7b913d6aeeef2a2ad56ae41f3702b20a236"

/-- The bytes of the script. -/
def script : Bytes := h "1450b0e488d4fa44441e3e4cedfb008b6e0b473d62144bd0c2549720ecb3bca01f11b0e7b14b4eedd6711412059ba14d97f2b7f03bc5fc0ab63b5d478c52b91404c26dfe6d820461ef2a866f2e61b4d2083aec39148ed51e84ff6e66ad43aac8ed7c8e5a5c9146cfd014d1187eda33eb26e74081de6aeeeede9fa6c7b95c14a362f18e4cd4bcbc48d433fe13a9c4d30b5c55911447030b25d5b87de062dde4b3feb21643c211f50114a25a17ee65d405590a120bb79279ef8a6124e4ac14fac29e6dc404373c51438b3529f51fbc3e549ab114d81780582f17a5e1434270dcb796c912b55f2456148a437e5ffb986e659b409ef78e86d1ed2bd79b7c149dd6c72853d22e0f3ff77898c3e2580d262ce44614d58b4ffab5cce48224f48a8cdaa47cc2cdf8d1fa1435b9230a6cb6b862ba2cc90e1be18588bb35fb7c148415d9b1095ca505fcaf0cde9cf011c15b9a7e5e14f215fa4c29d7b10f5437663c97e645095e8e12cf14d152a780a1e80ccc55699e620e9b8e121bdde5071404e3e3eb30ed3347290d1644b718936385e7ef151426b6fbdfbb5af0b884c0847b8893814d2f874d4a143edd554f71f4fc171aff98beff542c7f17e15c8a1416cf24f6e18bdadbc5542c8fcae8813292f291141489d188acb70b19e7696e792c02b03e37f05ff5be14f0e44a964799c984afadec9a78fb6a1879044e03147cd6afff29f1cdd78235a0cebba8764849285ebd14d2f04179e04048d92cee600d018f994964a8f3c714ebedd4385a3ef46b5bf26352de5dc0196bdab83214ab30641e72b38f2bb59cf94101f3c28ed214b037149a5216cc87b206b8ef20c63e82ff50b8c2aad9ed14df9deaf81110330da9430c9920527cd45004d0e114149bb88aa8cd8ece97bcb53283568fea3a0b15911472ca7cbaeb9b09caccb4cb71f7224483449909b3149436da7cb947608a5f2dd18e8a656230059c456714e7b7fc1aaaad5976a9f4d0d66f8be9d42fe3751d14cea4d39309a01007dc83ecb875bb779a2f0f99fc143f253020526c368d2bc5c2a6627a81b11fcfc5fe14d7d1bb31709d3c15419315e3cb583209b6cda0701438a0d47979f7ce9c44b3188cf5d6e06b46c2d3d814a2ee75ee39c7b8d31dfceaf574d338822b29330a1481b7d8c1533d885bc1a4c80bab3cdb05f1c61bd314765a395089987d98231bd83ba544c218bed4c3d9143515234b94c55b2751f8a84559232093ac2abb1d1401f8cde27fa85b708fceff30491071201ac1777d1485ddb3b467e4914774b5dff5621b87d4e79ce7b7147a021db279954bdb266c39d8cf435b922851dac914ae00030a6e66bfae174b4207e9e062c86a4e8c9314181f1c6800e36c1ce8ae6c03ae2802b5f9e79f3414151578845d57c90765e3028582fc73baf20b526d14889338814c21117bc02879109e110c72692d1c1f14880d57b591e1868100422cea20a5f6dcdbc039a1141d4e97b2171f0d911f40c7b943627a88b1a04c71149592c4d7961232d21a45b8d0bedaf87285148c7d144e4d6d6282cb61c0b27dc40512fd2704d359728f147a6b9da43e3ae6dc43934b0937588a775d5fd7fc14d42f42459ce9c99ae8eaf183f73f74c42e6b5d2e1446b4d309887a772662558ac7143373da784084fd149bfee05b90292af8efc9647d7b784d763e0dfb7b145e11910707980288ae9f58040bc0b68518afdd46144ee7c54934f320b1ee79a636263d05a97a51ef2e14497a161c46b91d82386fcf94d996838e379ae3d5144e718dba7e79b4e7fd0ac6d6519f1d90c337e8ba14b1e0d55e6efa95d929173e8c33bfe464220451a0149da282f2aefab76a4c29848b26ef66d223feaefe1474f4da909e6d173f61951123aa329231d2eddbc8144d8cff395957b1fa303b19d0efe26a2c29b05b4d146e9f626667939115cb6f5a26f030d73dbc301dc214bc7a6b26fa740b918c647b454bb691b300f1bb7414a49d96cd71dcfe42ff8e40d65e331c49dfef9bfe14fca99cc6d1cb393febf9f7e2951e9a8fdfe45f1e14aab83d40626417145625a34a4db380d288232d96145c7506d7fb5f6ccca5e29dafa5396b6603500ce614c1f05c4e051f0c7b713aa419d4d7a2465639997014e4362ac013aded934b3543c01264e2aa79f640cc142b8ed54d5e471ba3b34e18a60c51f41975fdb805140b2789d2ca474665a3b0747a5809222832be007814f5b3f73f185a7e3a1defbca2c2f30f6d5207aece14d0883db45b99ac03f3c91370612b7be70c61fdb914e2f1f846ad7b2de1d74f9623121d956036a4cb1514ed8e0a7fd5e0f5f26183cc8fdbd6b4b9b875141d014f797a015179a988014e7a7a01527aa6880151797a015379a98801507a51937a01547aa6880153797a015579a98801527a52937a01567aa6880155797a015779a98801547a53937a01587aa68801577a7a015879a988015a7a7a015b79a988015d7a7a015e79a98801607a7a016179a98801637a7a016479a9886d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d785379ad537982013a8878adabadad785379ad537982013b8878adabadad785379ad537982013b8878adabadad785379ad537982013b8878adabadad785379ad537982013b8878adabadad785379ad537982013b8878adabadad785379ad537982013b8878adabadad785379ad537982013b8878adabadad785379ad537982013b8878adabadad21023117b1f0748f66bd3044966e6670d7b913d6aeeef2a2ad56ae41f3702b20a236ac"

/-- The model writes these bytes. -/
theorem bytes_eq : lock.bytes = script := by decide +kernel

/-- The parser reads these bytes as the model's script. -/
theorem parse_eq : pparse script = some (lock.prefixOps.map POp.norm, lock.rest.norm) := by
  decide +kernel

theorem valid : lock.Valid := by unfold PinLock.Valid; decide +kernel

/-- Every commitment has 20 bytes: contract 4 makes it no number and contract 5 no key. -/
theorem len20 : ∀ c ∈ lock.pool, c.length = 20 := by decide +kernel

theorem chain : ∀ g ∈ lock.gates, g.first = false := by decide +kernel

theorem shape : lock.k = 4 ∧ lock.gates.length = 9 ∧ lock.pool.length = 79 := by
  decide +kernel

/-- **Every witness that these bytes accept,** for every environment under contract 3's companion
and contracts 4 and 5, every function `rip` for `OP_RIPEMD160`, and the first three contracts as
every statement about a script: for each position an index, the gate's items and, at the first 4,
a tag, and a last item; the indexes run `pinRun` on the 79 commitments in the order of the
stack, each position taking the hash of its opening and each pinned one the `rip` of its tag; these
13 entries with some rest are a rearrangement of the pool; every gate's four checks hold and
`T` has exactly the gate's length; the last item verifies under the key; the 10 script codes
are pairwise different; and gate `i` takes the places `i` and `i + 1`. -/
theorem sound {n : ℕ} [Fact n.Prime] {Ty : Type} (E : Env n Ty) (rip : Bytes → Bytes)
    (hnumb : NumberBytes E) (hlong : LongNumberContract E) (hkey : KeyLengthContract E)
    (w : List Bytes) (hacc : PinBytesAccept E rip script w) :
    ∃ idx tags ds rs last left sepEnd, w = pflat lock.k 0 idx tags rs ++ [last] ∧
      idx.length = lock.gates.length ∧ tags.length = lock.k ∧
      List.Forall₂ (fun x d => E.numOf x = some d) idx ds ∧
      pinRun lock.k 0 lock.pool.reverse ds =
        some (rs.map fun r => E.hash160 r.H, tags.map rip, left) ∧
      ((rs.map fun r => E.hash160 r.H) ++ tags.map rip ++ left).Perm lock.pool ∧
      PGatesRun E lock.gatesOff 0 lock.gates rs sepEnd ∧ CheckSig E sepEnd last lock.fresh ∧
      ((chainPlaces 0 rs).map fun p => script.drop p).Pairwise (· ≠ ·) ∧
      (∀ (i : ℕ) (r : PRead), rs[i]? = some r →
        (chainPlaces 0 rs)[i]? = some r.posX ∧ (chainPlaces 0 rs)[i + 1]? = some r.posY) :=
  pin_bytes_chain E rip hnumb hlong hkey lock script parse_eq valid len20 chain w hacc

end PinLevel64

end Gate
