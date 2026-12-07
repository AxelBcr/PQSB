/-
PinLevel72: the P2WSH lock with pins, given as its bytes. Written by `gate-proof/check/chain_instance.py`
from the bytes alone; do not edit by hand.

Level 72 of the PQSB repository, `PinLock.generate((57, 59, 59, 59, 59, 59, 59, 59, 59), 79, 4)` of
`qsb2/p2wsh_pins.py`, branch `pqai-btc-pins` at commit 36660a8; it is not in `LEVELS`. Built by
`script_of(coms, pub, limits, k)` from the public test label 'p2wsh pins check'. Its
secrets follow from that label: a test lock, never to be funded.

1,985 bytes, 9 gates that ask [57, 59, 59, 59, 59, 59, 59, 59, 59] bytes, 79 commitments, pins at the first 4
positions, no clamp, no separator between gates (the chain).

`bytes_eq` and `parse_eq` are checked by Lean's kernel, which runs the model's script and the
parser of `PinsBytes.lean` on these bytes (`decide +kernel`, no axiom). `sound` is
`pin_bytes_chain` for them.
-/
import GateProof.PinsBytes

namespace Gate

namespace PinLevel72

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
    h "8b21e103328b184539a8e74e2da6156d539632d3",
    h "31b13f39f24f2da5eb073fff6232485f03114046",
    h "7ce37dca3cb13a5d197b03dcff7721a0c4930f22",
    h "b2c88e4accee5cb642f6b69714216f0c0e47a5bb",
    h "6858fddc11747d4d8b161a020b1f38ac6c91a0c7",
    h "bbd96f6bc95a5d499f65db5bd9047501c5069860",
    h "f4b4995ea97bec220a1078a6d6741ab88a5c57a5",
    h "4ea4f0f9014c0973f3750902219f690748ca8c9a",
    h "3c7fe725c9af918593c35638854135ad4d690a1b",
    h "d3d72fbc20b4db8042e4ef2f077bc1245684c89c",
    h "9261aadbab9347e299178c67f063cc54de907127",
    h "74d4cd4a709f3f2161d5ccdcd7985576d76a2251",
    h "a27e6d5ae45f100e6d5425654ebed9c05ef440fa",
    h "93f9866fb631643714e37bccdaa0e08aa3e9d082",
    h "0d8b78dca31f16f22cf5d6d48260d37b7be81f03",
    h "c5ac5ee0e15d9e155c57550cb7634bc29d6a3b3e",
    h "eb1cd640972ed130b7829ab711e9cdc8c79ee636",
    h "ebb8f7db93269e5b0454c49bdef62832f1651d7b",
    h "6471a94cd1474947e50fa5b380bf7e44863c3cbc",
    h "fb43df682b9e29cfb5945c94ec1839edb2f51634",
    h "f5d154297571f42de92ee9df4844bcbdb9811335",
    h "85cbcecdbfa3c9d9c567b1817c37710dded304d7",
    h "cf0e0c3c59d846f2135e2bfab9d36d3189405a06",
    h "15d35956fdb3a9ab9a5886c3dde253320c45d937",
    h "aab3b484b91199aaa87544ae4dd559f0edff5d1b",
    h "6652b3edc12b766261cae1b14eca9884a0fbd34f",
    h "a3afc8b382127e3be1b9ab6f4c190b29e1e83da9",
    h "27932c24d84bdb4a23aaf2d033d9ccf5439228b0",
    h "d5c4dcea1def1b555dbd04503b5f9d5ca1abad26",
    h "569183458da57cb74acdac423b9eb4c24c3d974d",
    h "2b4296e4c65197b3ec12a277afab44406a755251",
    h "64856c1f6af2b1704f4eecfe6e085733ca76c74b",
    h "1832917072a0190ff7e7f0c429bcfe1473b08b4a",
    h "49d2d91706b1a7dff2d568ae7020d67f764f331f",
    h "af9ed5a2bd5485aff17d37770f4988d435a5f2ce",
    h "760544eec1462ddea4058e4f9c54c07736698295",
    h "90c0872ce8ef34244284a1aa92dce65144f9cf31",
    h "2c91a258782428865c9cbd8cd0e82263527c59cd",
    h "bd36cd3a28c45a911ffb76b764f31512b3a3653c",
    h "ed573c8795f4a8a942a88b996aa335f7837a43ec",
    h "731cadb68f7d4975e8e2f1b34e7e66e8f37bfbda",
    h "1abf3ff8845e430380e77713d05a948e5ae8778e",
    h "7eae1aff95bd3ecb047e7ade363595721cc45593",
    h "ac2cd76388de0fcd585fde9d036afc40b77e7985",
    h "32ed4db417f88525938a5c750d1bcbab9b4733d9",
    h "f39f41cf88cfc5ff794eb45a782c2350b83f32eb",
    h "89300a505d4d75db85d55390597a3aae38d57830",
    h "10f7639213aa49a1b00dda54bfdc578724356b91",
    h "b5de49bd80abe4a2939d2145b5b84a37c1bdac2d",
    h "123fbcf1af31de2210a6dc1138c35edf4ed6b933",
    h "416a4cdb47d7fb4ea98f3d6ed05523b28cc59ccb",
    h "9e6ed061356aa99ee22351efea315f1f5e0746e4",
    h "d6f22e1cdea3cde2384d59465283bc8107b96782",
    h "542812854e2426618a1ad6292f2603ccf4407dd1",
    h "02dedb9d87187487be0646a433aea25c1293ef34",
    h "4b46f0c9be12d7b93afde8f0bc75b50d3bcf73ea",
    h "4fff6b23c2995f00ef7b693b242512f1db1ea00f",
    h "03cf00a25032056c3e54a5f7193287c91751463a",
    h "a4e19ed58a793dc310fabeaa6519be335bb47ede",
    h "b2e61c56fe5d7d3f2935a971ca2034ce43a7a037",
    h "17fe79b2dda4152dea6160c590d6c7d44ff8b1e0",
    h "cbff19eecfdc3a115a98c10ef3b67c99e86aed84",
    h "9068d8a32e8795d8ca173b300ad7ede35492536e",
    h "40ed35f9dbd3ac6be86cabcc742338567934b1f6",
    h "1852362dd5ce7e83da18626fcf71e1258e0e1fce",
    h "8de63cae7fcba98b4b4c9234c87e9bc3362e15ca",
    h "8a07ad8f26d04a9598c63b01ef738219ee68409c",
    h "141d3653764403caff0eeb8fe976cdc1eead4d0c",
    h "982ed06af4071cbe12618ae8f2e970c8d6392f04",
    h "771af81a5f42904bbdb30181edc26e024946f09f",
    h "61d7c8bb458027dfe0829b7530c0ba788fc71934",
    h "1ce85c850de39e6536105c2cd6dab84bdb105381",
    h "07a3e859bc212aeffd1b929d17953358a4b49116",
    h "ebfff78d2e40136aa14b46d8272a29bfa7389e3c",
    h "e2dc6f61e0c060048e8a5ab95a43c247db934ff2",
    h "aa0bcae781ce9dd7f3490cad257367c1bc60b0be",
    h "f365453f492d1412aa2a48f953b6278bf25c9aa8",
    h "791440055e7900add3208b47b0838fb6f3277c28",
    h "06c55967e5ef8958fc110f755d71c2e6911c36c1"]
  k := 4
  gates := [⟨false, 57⟩, ⟨false, 59⟩, ⟨false, 59⟩, ⟨false, 59⟩, ⟨false, 59⟩, ⟨false, 59⟩, ⟨false, 59⟩, ⟨false, 59⟩, ⟨false, 59⟩]
  fresh := h "036b8617b0bfc42de748354205de036ed2b71e4915c4ce7edca26c538cc7ee493e"

/-- The bytes of the script. -/
def script : Bytes := h "148b21e103328b184539a8e74e2da6156d539632d31431b13f39f24f2da5eb073fff6232485f03114046147ce37dca3cb13a5d197b03dcff7721a0c4930f2214b2c88e4accee5cb642f6b69714216f0c0e47a5bb146858fddc11747d4d8b161a020b1f38ac6c91a0c714bbd96f6bc95a5d499f65db5bd9047501c506986014f4b4995ea97bec220a1078a6d6741ab88a5c57a5144ea4f0f9014c0973f3750902219f690748ca8c9a143c7fe725c9af918593c35638854135ad4d690a1b14d3d72fbc20b4db8042e4ef2f077bc1245684c89c149261aadbab9347e299178c67f063cc54de9071271474d4cd4a709f3f2161d5ccdcd7985576d76a225114a27e6d5ae45f100e6d5425654ebed9c05ef440fa1493f9866fb631643714e37bccdaa0e08aa3e9d082140d8b78dca31f16f22cf5d6d48260d37b7be81f0314c5ac5ee0e15d9e155c57550cb7634bc29d6a3b3e14eb1cd640972ed130b7829ab711e9cdc8c79ee63614ebb8f7db93269e5b0454c49bdef62832f1651d7b146471a94cd1474947e50fa5b380bf7e44863c3cbc14fb43df682b9e29cfb5945c94ec1839edb2f5163414f5d154297571f42de92ee9df4844bcbdb98113351485cbcecdbfa3c9d9c567b1817c37710dded304d714cf0e0c3c59d846f2135e2bfab9d36d3189405a061415d35956fdb3a9ab9a5886c3dde253320c45d93714aab3b484b91199aaa87544ae4dd559f0edff5d1b146652b3edc12b766261cae1b14eca9884a0fbd34f14a3afc8b382127e3be1b9ab6f4c190b29e1e83da91427932c24d84bdb4a23aaf2d033d9ccf5439228b014d5c4dcea1def1b555dbd04503b5f9d5ca1abad2614569183458da57cb74acdac423b9eb4c24c3d974d142b4296e4c65197b3ec12a277afab44406a7552511464856c1f6af2b1704f4eecfe6e085733ca76c74b141832917072a0190ff7e7f0c429bcfe1473b08b4a1449d2d91706b1a7dff2d568ae7020d67f764f331f14af9ed5a2bd5485aff17d37770f4988d435a5f2ce14760544eec1462ddea4058e4f9c54c077366982951490c0872ce8ef34244284a1aa92dce65144f9cf31142c91a258782428865c9cbd8cd0e82263527c59cd14bd36cd3a28c45a911ffb76b764f31512b3a3653c14ed573c8795f4a8a942a88b996aa335f7837a43ec14731cadb68f7d4975e8e2f1b34e7e66e8f37bfbda141abf3ff8845e430380e77713d05a948e5ae8778e147eae1aff95bd3ecb047e7ade363595721cc4559314ac2cd76388de0fcd585fde9d036afc40b77e79851432ed4db417f88525938a5c750d1bcbab9b4733d914f39f41cf88cfc5ff794eb45a782c2350b83f32eb1489300a505d4d75db85d55390597a3aae38d578301410f7639213aa49a1b00dda54bfdc578724356b9114b5de49bd80abe4a2939d2145b5b84a37c1bdac2d14123fbcf1af31de2210a6dc1138c35edf4ed6b93314416a4cdb47d7fb4ea98f3d6ed05523b28cc59ccb149e6ed061356aa99ee22351efea315f1f5e0746e414d6f22e1cdea3cde2384d59465283bc8107b9678214542812854e2426618a1ad6292f2603ccf4407dd11402dedb9d87187487be0646a433aea25c1293ef34144b46f0c9be12d7b93afde8f0bc75b50d3bcf73ea144fff6b23c2995f00ef7b693b242512f1db1ea00f1403cf00a25032056c3e54a5f7193287c91751463a14a4e19ed58a793dc310fabeaa6519be335bb47ede14b2e61c56fe5d7d3f2935a971ca2034ce43a7a0371417fe79b2dda4152dea6160c590d6c7d44ff8b1e014cbff19eecfdc3a115a98c10ef3b67c99e86aed84149068d8a32e8795d8ca173b300ad7ede35492536e1440ed35f9dbd3ac6be86cabcc742338567934b1f6141852362dd5ce7e83da18626fcf71e1258e0e1fce148de63cae7fcba98b4b4c9234c87e9bc3362e15ca148a07ad8f26d04a9598c63b01ef738219ee68409c14141d3653764403caff0eeb8fe976cdc1eead4d0c14982ed06af4071cbe12618ae8f2e970c8d6392f0414771af81a5f42904bbdb30181edc26e024946f09f1461d7c8bb458027dfe0829b7530c0ba788fc71934141ce85c850de39e6536105c2cd6dab84bdb1053811407a3e859bc212aeffd1b929d17953358a4b4911614ebfff78d2e40136aa14b46d8272a29bfa7389e3c14e2dc6f61e0c060048e8a5ab95a43c247db934ff214aa0bcae781ce9dd7f3490cad257367c1bc60b0be14f365453f492d1412aa2a48f953b6278bf25c9aa814791440055e7900add3208b47b0838fb6f3277c281406c55967e5ef8958fc110f755d71c2e6911c36c1014f797a015179a988014e7a7a01527aa6880151797a015379a98801507a51937a01547aa6880153797a015579a98801527a52937a01567aa6880155797a015779a98801547a53937a01587aa68801577a7a015879a988015a7a7a015b79a988015d7a7a015e79a98801607a7a016179a98801637a7a016479a9886d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d785379ad53798201398878adabadad785379ad537982013b8878adabadad785379ad537982013b8878adabadad785379ad537982013b8878adabadad785379ad537982013b8878adabadad785379ad537982013b8878adabadad785379ad537982013b8878adabadad785379ad537982013b8878adabadad785379ad537982013b8878adabadad21036b8617b0bfc42de748354205de036ed2b71e4915c4ce7edca26c538cc7ee493eac"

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

end PinLevel72

end Gate
