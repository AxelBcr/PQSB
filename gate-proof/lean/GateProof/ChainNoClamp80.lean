/-
ChainNoClamp80: the P2WSH lock without a clamp, given as its bytes. Written by `gate-proof/check/chain_instance.py`
from the bytes alone; do not edit by hand.

Level 80 of `qsb2/p2wsh.py`, branch `pqai-btc-main` at commit 44d80c3, built by
`script_of(coms, pub, limits, clamp=False)` from the public test label 'p2wsh no clamp check'. Its
secrets follow from that label: a test lock, never to be funded.

2,205 bytes, 10 gates that ask [58, 58, 58, 58, 59, 59, 59, 59, 59, 59] bytes, 90 commitments, no clamp, each index next to
its gate's items, no separator between gates (the chain).

`bytes_eq` and `parse_eq` are checked by Lean's kernel, which runs the model's script and the
parser on these bytes (`decide +kernel`, no axiom). `sound` is `npool_bytes_chain` of
`NoClamp.lean` for them.
-/
import GateProof.NoClamp

namespace Gate

namespace ChainNoClamp80

/-- A hex digit, lower case. -/
def hd (c : Char) : ℕ := if c.toNat ≤ 57 then c.toNat - 48 else c.toNat - 87

/-- Bytes from hex digits, two at a time. -/
def hx : List Char → Bytes
  | a :: b :: rest => UInt8.ofNat (hd a * 16 + hd b) :: hx rest
  | _ => []

def h (s : String) : Bytes := hx s.toList

/-- The lock, as read from the bytes. -/
def lock : NPoolLock where
  pool := [
    h "d128ce38611e065ebf2abd3bfb0e7f5f4a229465",
    h "04c787d094dabac19838294cfbe2a477a3b35b03",
    h "bb7fd1e4ed491628ffb297c38b10c1873e59f7a0",
    h "d12941c2c664c6821f6ffb5fc88a225d120564ee",
    h "01f3f0034acde264bb38d968479264b9c0a7f2b2",
    h "c652a88d04713d6fa7585c11ee9aace2536dae29",
    h "47d1de5bac32108c560a64555ae425aa9e4a938a",
    h "7bd4dfbf1023de9da99aa444a5ebd077ed482ca8",
    h "3af60589cfb612a7efa57dc78c440f06d34aaa9e",
    h "0a3383dca03761b5620861f2872705fd6ace2ae5",
    h "d0e8b7b002fd83f2b64c9d5be328784ed119ac69",
    h "33b630459479aeaed00a3314a6298d60367a31a4",
    h "cdfedbab5d1b6e1e2d41777145a3663750cb4006",
    h "26b5702acadf43a266aeccda64ffc9512f6a7896",
    h "0a9f60d8f8213d5eed2a5e26e6d97bc83ef37989",
    h "5eee63333f34bd532497dc05a76a3a043485a36f",
    h "6d000ec6d59e9133fb64b0d3a825ea6b387c0354",
    h "935a734fe0353f35110ae6f9f3007368cac5fbdd",
    h "2c67534df13c9bb9834b4fe4a7d32cf9d9fe8485",
    h "c7f77cb94d60591f75c3d4a3587069550eda4c35",
    h "acb7a4dc4b5e7fad2c67723f48700917ca38de8a",
    h "4b3566c69a2c4f80d9b4710ca13565f711571f01",
    h "b8e16c0e4094430b92ec7196eb043f8d5a544e9e",
    h "bfe02ddac6228f32701a3572b711e29cd114ee8b",
    h "ac2e632b8483e80e9ebbc2b58f5b498351c0c657",
    h "896de7538235ed52fda1468df5562e84dc5779d5",
    h "d5f580b57ae015977dde9cb437aaa15ea329a643",
    h "b71bb0fd593f0c524707f4c28d003f283bb67aa2",
    h "d1220396bb7c0bbc25c12db01e53b7e2ab80139b",
    h "0db4e1a9a2d3b68bdae40784aa9be4107d732e33",
    h "74d742f0d55d13a7bf47eba864035d431cb92171",
    h "e54b97420793369796a290db998690705ccdeecf",
    h "ace0d0e4e4fb5a71bcdaaa44325b8d17a7db25f3",
    h "a52b9ba83e5da83abf1acd1e03ed1ba0ba0d330b",
    h "f46cdf9dcffc81223dc01618b9b4c24c83fc48a9",
    h "9abbb7c1c66db95d1062083bdf567baa66f38bfe",
    h "95c4a9f810e8626eb05aedd6e8e569d3fe249d10",
    h "2dbf9152cc2c46c12364383e232feba641b7d411",
    h "2add55c30eda1259c1e33c883f6e2635c9524464",
    h "4630989d3d1e0671f850ae41a7cb5a87016c6eea",
    h "2c3d5ce36663020bed26e4f96bcf7f9152ef4630",
    h "893356cca124b8b8dcf7d668afe8198492a9c3bf",
    h "c3bd0f7c811a2475057be30d19da2f95d8cbe3ee",
    h "d3d076401ccbe6305be097070f36dfd07d622584",
    h "2436fb99958737df762a6a6003e6c28a4b7d8ad9",
    h "82bb6cb5de085351a2413231c60f79b2c2039732",
    h "b033652b3d94f1deb0c98e510ad3d82f0e3d4cc2",
    h "a5e21e11e2f7e27081d38fbd470b73cd7300d4de",
    h "a212ec1ed5ee3d56baa5c52f95130fd6883bd471",
    h "6cd590c3fca04be8eafa6a4b704069d23e1742bd",
    h "e3d01ab6e06d645b395bbb4459a35fe2340e947c",
    h "5fb5c4ef5d9b4ea0fb78d09c8455633a73efae5e",
    h "41a4194840e7a1ad0b005eaf5f342eb6772e8619",
    h "704c3e2cd3974767b46879db2266afc0303655f3",
    h "596edb2ad376cb29754312e5bc4acdd0b3c5f756",
    h "26638142e2b737d2b43b1c8e86658ce552c750e6",
    h "641129e0a578874edefe9d35929169916cefb797",
    h "248b3ab22850eaa484cf83d6bf453f66e7e82f5b",
    h "8581fb5b69fec6dc8cda3305f9e4521c0fa2375a",
    h "933e779e3affc8229fae27eba10a23a1d1e22de3",
    h "f3788cf608cf746d082a9368d91f123e03b01259",
    h "5b620788aa48772af3569aac3b12638ab914099d",
    h "ba987a494216b001f2a3b9d9c6c3f85b286fdf6f",
    h "bfe44aa896a3a7ee0eaaf14f2535ae601006071c",
    h "3c02d7e3ad099a86d3cd067ba955c80a9f90b9e0",
    h "33b21f59a520ecbe260fe07cb5c620cdffbec359",
    h "aeff277081f58536dd6b332d443ede344f878fdd",
    h "f16b8f7faffebea1e37d50c83343a0b814159ee0",
    h "e8517c707a5cea902dc328c107133a0d29c203e2",
    h "aed4b794cfda9a0a4a4d5f5754eb3d2a4b5e0397",
    h "791102cc743d213c08f647f9242a93cecbaf1ac9",
    h "b3f1b6ae6f7bb5ec0b1bdb5cf10482e91552c5e4",
    h "47c417745c9f80938e91d065e16f6304620b9e31",
    h "1f52e9c4476424b5a0760fb3f09013bcfbd4a6ba",
    h "ce1d6a35acd56a79be03070aeeb5e5c8f3aa754a",
    h "33cc72b41d4da798cea7e7b8dfc03dbee1d7ea5b",
    h "bb38809633c90c8ac2b5d42dc81dd676261155b5",
    h "b77af24c667b5921363ac7fac20d28df7a07776c",
    h "78af515d7360566874b1a961649a7c5a4a38e5d7",
    h "edaf7c2dbbbfa46db80b7fcdb53109a25e24f006",
    h "2f6bf2995f22aea2bd926482aad3c2042730ec8e",
    h "ad5540da65a91d283197449a9a8d29606ee482b1",
    h "048a556f9b0900b1642e9cdce39b467740f9bb2e",
    h "63916f0df173dc94c575c5cd6399356d77b8976b",
    h "6be439ed7fcd47c71fd13d18d2dc8a20d42d93e1",
    h "1ef672b0ec0e50a53815760fae2995994a00415c",
    h "579cce5891579af67e48a05fe2bd6f63b84190fb",
    h "77214d064e10ac4187f17793065427ee26f73742",
    h "f65d160df6ec1ae23096f7256fd2b6ea167e470d",
    h "e448154f88bc5a9882f01a2553c7c19c45b29bc7"]
  gates := [⟨false, 58⟩, ⟨false, 58⟩, ⟨false, 58⟩, ⟨false, 58⟩, ⟨false, 59⟩, ⟨false, 59⟩, ⟨false, 59⟩, ⟨false, 59⟩, ⟨false, 59⟩, ⟨false, 59⟩]
  fresh := h "03b9292fb756884d0a2e527d72a2bd6909ef12fb04dcde54691a54b96f49018972"

/-- The bytes of the script. -/
def script : Bytes := h "14d128ce38611e065ebf2abd3bfb0e7f5f4a2294651404c787d094dabac19838294cfbe2a477a3b35b0314bb7fd1e4ed491628ffb297c38b10c1873e59f7a014d12941c2c664c6821f6ffb5fc88a225d120564ee1401f3f0034acde264bb38d968479264b9c0a7f2b214c652a88d04713d6fa7585c11ee9aace2536dae291447d1de5bac32108c560a64555ae425aa9e4a938a147bd4dfbf1023de9da99aa444a5ebd077ed482ca8143af60589cfb612a7efa57dc78c440f06d34aaa9e140a3383dca03761b5620861f2872705fd6ace2ae514d0e8b7b002fd83f2b64c9d5be328784ed119ac691433b630459479aeaed00a3314a6298d60367a31a414cdfedbab5d1b6e1e2d41777145a3663750cb40061426b5702acadf43a266aeccda64ffc9512f6a7896140a9f60d8f8213d5eed2a5e26e6d97bc83ef37989145eee63333f34bd532497dc05a76a3a043485a36f146d000ec6d59e9133fb64b0d3a825ea6b387c035414935a734fe0353f35110ae6f9f3007368cac5fbdd142c67534df13c9bb9834b4fe4a7d32cf9d9fe848514c7f77cb94d60591f75c3d4a3587069550eda4c3514acb7a4dc4b5e7fad2c67723f48700917ca38de8a144b3566c69a2c4f80d9b4710ca13565f711571f0114b8e16c0e4094430b92ec7196eb043f8d5a544e9e14bfe02ddac6228f32701a3572b711e29cd114ee8b14ac2e632b8483e80e9ebbc2b58f5b498351c0c65714896de7538235ed52fda1468df5562e84dc5779d514d5f580b57ae015977dde9cb437aaa15ea329a64314b71bb0fd593f0c524707f4c28d003f283bb67aa214d1220396bb7c0bbc25c12db01e53b7e2ab80139b140db4e1a9a2d3b68bdae40784aa9be4107d732e331474d742f0d55d13a7bf47eba864035d431cb9217114e54b97420793369796a290db998690705ccdeecf14ace0d0e4e4fb5a71bcdaaa44325b8d17a7db25f314a52b9ba83e5da83abf1acd1e03ed1ba0ba0d330b14f46cdf9dcffc81223dc01618b9b4c24c83fc48a9149abbb7c1c66db95d1062083bdf567baa66f38bfe1495c4a9f810e8626eb05aedd6e8e569d3fe249d10142dbf9152cc2c46c12364383e232feba641b7d411142add55c30eda1259c1e33c883f6e2635c9524464144630989d3d1e0671f850ae41a7cb5a87016c6eea142c3d5ce36663020bed26e4f96bcf7f9152ef463014893356cca124b8b8dcf7d668afe8198492a9c3bf14c3bd0f7c811a2475057be30d19da2f95d8cbe3ee14d3d076401ccbe6305be097070f36dfd07d622584142436fb99958737df762a6a6003e6c28a4b7d8ad91482bb6cb5de085351a2413231c60f79b2c203973214b033652b3d94f1deb0c98e510ad3d82f0e3d4cc214a5e21e11e2f7e27081d38fbd470b73cd7300d4de14a212ec1ed5ee3d56baa5c52f95130fd6883bd471146cd590c3fca04be8eafa6a4b704069d23e1742bd14e3d01ab6e06d645b395bbb4459a35fe2340e947c145fb5c4ef5d9b4ea0fb78d09c8455633a73efae5e1441a4194840e7a1ad0b005eaf5f342eb6772e861914704c3e2cd3974767b46879db2266afc0303655f314596edb2ad376cb29754312e5bc4acdd0b3c5f7561426638142e2b737d2b43b1c8e86658ce552c750e614641129e0a578874edefe9d35929169916cefb79714248b3ab22850eaa484cf83d6bf453f66e7e82f5b148581fb5b69fec6dc8cda3305f9e4521c0fa2375a14933e779e3affc8229fae27eba10a23a1d1e22de314f3788cf608cf746d082a9368d91f123e03b01259145b620788aa48772af3569aac3b12638ab914099d14ba987a494216b001f2a3b9d9c6c3f85b286fdf6f14bfe44aa896a3a7ee0eaaf14f2535ae601006071c143c02d7e3ad099a86d3cd067ba955c80a9f90b9e01433b21f59a520ecbe260fe07cb5c620cdffbec35914aeff277081f58536dd6b332d443ede344f878fdd14f16b8f7faffebea1e37d50c83343a0b814159ee014e8517c707a5cea902dc328c107133a0d29c203e214aed4b794cfda9a0a4a4d5f5754eb3d2a4b5e039714791102cc743d213c08f647f9242a93cecbaf1ac914b3f1b6ae6f7bb5ec0b1bdb5cf10482e91552c5e41447c417745c9f80938e91d065e16f6304620b9e31141f52e9c4476424b5a0760fb3f09013bcfbd4a6ba14ce1d6a35acd56a79be03070aeeb5e5c8f3aa754a1433cc72b41d4da798cea7e7b8dfc03dbee1d7ea5b14bb38809633c90c8ac2b5d42dc81dd676261155b514b77af24c667b5921363ac7fac20d28df7a07776c1478af515d7360566874b1a961649a7c5a4a38e5d714edaf7c2dbbbfa46db80b7fcdb53109a25e24f006142f6bf2995f22aea2bd926482aad3c2042730ec8e14ad5540da65a91d283197449a9a8d29606ee482b114048a556f9b0900b1642e9cdce39b467740f9bb2e1463916f0df173dc94c575c5cd6399356d77b8976b146be439ed7fcd47c71fd13d18d2dc8a20d42d93e1141ef672b0ec0e50a53815760fae2995994a00415c14579cce5891579af67e48a05fe2bd6f63b84190fb1477214d064e10ac4187f17793065427ee26f7374214f65d160df6ec1ae23096f7256fd2b6ea167e470d14e448154f88bc5a9882f01a2553c7c19c45b29bc7015a7a7a015b79a988015d7a7a015e79a98801607a7a016179a98801637a7a016479a98801667a7a016779a98801697a7a016a79a988016c7a7a016d79a988016f7a7a017079a98801727a7a017379a98801757a7a017679a9886d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d785379ad537982013a8878adabadad785379ad537982013a8878adabadad785379ad537982013a8878adabadad785379ad537982013a8878adabadad785379ad537982013b8878adabadad785379ad537982013b8878adabadad785379ad537982013b8878adabadad785379ad537982013b8878adabadad785379ad537982013b8878adabadad785379ad537982013b8878adabadad2103b9292fb756884d0a2e527d72a2bd6909ef12fb04dcde54691a54b96f49018972ac"

/-- The model writes these bytes. -/
theorem bytes_eq : lock.bytes = script := by decide +kernel

/-- The parser reads these bytes as the model's script. -/
theorem parse_eq : parse script = some lock.prog.norm := by decide +kernel

theorem valid : lock.Valid := by unfold NPoolLock.Valid; decide +kernel

/-- Every commitment has 20 bytes: contract 4 makes it no number and contract 5 no key. -/
theorem len20 : ∀ c ∈ lock.pool, c.length = 20 := by decide +kernel

theorem chain : ∀ g ∈ lock.gates, g.first = false := by decide +kernel

theorem shape : lock.gates.length = 10 ∧ lock.pool.length = 90 := by
  decide +kernel

/-- **Every witness that these bytes accept,** for every environment under contract 3's companion
and contracts 4 and 5, and the first three contracts as every statement about a script: the gates'
items with an index in front of each, and a last item; the openings' hashes with some rest are a
rearrangement of the 90 commitments, so no pick took an item from under the pool; every gate's
four checks hold and `T` has exactly the gate's length; the last item verifies under the key; the
11 script codes are pairwise different; and gate `i` takes the places `i` and `i + 1`. -/
theorem sound {n : ℕ} [Fact n.Prime] {Ty : Type} (E : Env n Ty) (hnumb : NumberBytes E)
    (hlong : LongNumberContract E) (hkey : KeyLengthContract E) (w : List Bytes)
    (hacc : BytesAccept E script w) :
    ∃ idx left rs last sepEnd, w = iflat idx rs ++ [last] ∧
      idx.length = lock.gates.length ∧ ((rs.map fun r => E.hash160 r.H) ++ left).Perm lock.pool ∧
      PGatesRun E lock.gatesOff 0 lock.gates rs sepEnd ∧ CheckSig E sepEnd last lock.fresh ∧
      ((chainPlaces 0 rs).map fun p => script.drop p).Pairwise (· ≠ ·) ∧
      (∀ (i : ℕ) (r : PRead), rs[i]? = some r →
        (chainPlaces 0 rs)[i]? = some r.posX ∧ (chainPlaces 0 rs)[i + 1]? = some r.posY) :=
  npool_bytes_chain E hnumb hlong hkey lock script parse_eq valid len20 chain w hacc

end ChainNoClamp80

end Gate
