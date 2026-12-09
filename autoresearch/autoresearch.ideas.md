# Ideas backlog (not pursued in the 2026-12-09 runs)

- Theorem 2 for a picking signer as a whole game: today only the per-try and Step 3 terms are stated (`Josh/Pick.lean`,
  `ForgerBound.step3_pick`); a full `unforgeable` with a signer that returns any of n passing rounds would bound a whole
  picking strategy. Size L.
- A lower bound for the real locks (not the toy): needs near-disjointness of the challenge sets of different passing
  answers for the lock with tags. Size L.
- The KEY in flight against the lock with tags at 113 commitments: needs a tags version of the KEY pool bridge and the
  forger stop term (`favilla_key_lock_in_flight_*` stays at E <= 110, lock with pins). Size L.
- 32-byte commitments: a new disjointness argument replacing `Shaped` / `hdisj_links_of` (`Josh/Last32.lean` shows why the
  current one fails), then the lock theorems at 32 bytes. Size L.
- Quantum queries (QROM): not planned.
- Weak mappings to tighten: A3.4, A3.9, A4.10 map to theorems whose statement shows the hypothesis; an `example` restating
  the claimed shape would be stronger.
