import Introspection.Compose.Basic

/-! An accepted spend verifies in the base scheme: from the selection arguments for every
    component (`SegwitBridge`, `LegacyBridge`) to the verification of `segwitBase`,
    `legacyBase` and `favillaBase` at the keys that their builders return.

    * `segwit_flight_valid`: a witness that the PQSB-segwit lock accepts in flight gives,
      through `ext`, `h + c` components that `segwitBase` verifies.
    * `legacy_flight_valid`: the same for PQSB-legacy and `legacyBase` (alias openings
      included).
    * `favilla_flight_valid`: the same for the Favilla KEY and `favillaBase`, whose chain points
      are the hash points of the KEY's oracle (`chainPt`).

    Proof. The bridges need commitments of 20 bytes: every commitment is the last link of
    its chain, read through `read .ripemd160` or `read .sha1` (`length_read_of_ne`), as in
    `segwitChain_pk_length` (through `mem_support_retry`), `favilla_pk_length`, and for
    PQSB-legacy `pkOf` of `deployedKey` (`legacyLen`, `legacyTag`: the last link of a scalar
    entry is SHA1, of a list entry RIPEMD160). The signature checks of every transaction
    satisfy `EnvOk` (`henv`), and for PQSB-legacy the key satisfies `KeyOk` (a premise). Then
    the verification is `true && decide (Valid ..)` (`Chain.scheme`, `schemeA`,
    `Derive.coreScheme`; `withRetry` and `withLeak` keep it), and the bridge gives `Valid`.
    For the Favilla KEY, `walk (chainPt enc) dec G` is `walk enc dec (fun x => G (.inl x))`
    (by induction on the number of links, as `walk_favilla`), so `Valid` under `G` with
    `chainPt` is `Valid` under `G ∘ .inl`. -/
namespace Introspection.PQSB
open OracleComp OracleSpec Introspection.Malleable Introspection.Malleable.Chain

/-- A commitment of PQSB-legacy has 20 bytes: its last link is SHA1 or RIPEMD160. -/
private theorem flight_legacy_pk_length (S K : ℕ) (H : Point → Answer)
    (x : Fin (S + K) → Bytes) (e : Fin (S + K)) :
    (pkOf (legacyLen S K) (enc (legacyTag S K)) (dec (legacyTag S K)) H x e).val.length = 20 := by
  obtain ⟨j, hj⟩ : ∃ j, legacyLen S K e = j + 1 :=
    ⟨_, (Nat.succ_pred_eq_of_pos (legacy_hlen S K e)).symm⟩
  have ht := (legacy_shaped S K e).2
  rw [hj, Nat.add_sub_cancel] at ht
  simp only [pkOf, hj, walk_succ, Nat.zero_add, dec]
  exact length_read_of_ne ht _

/-- A walk under the KEY's oracle `G` at the chain points is a walk under the hash oracle
    `fun x => G (.inl x)`. -/
private theorem flight_walk_chainPt {B D Y Mn J : Type} {E : ℕ} (enc : Fin E → ℕ → B → D)
    (dec : Fin E → ℕ → Y → B) (G : Fav.Pt D Mn Y J → Y) (e : Fin E) (d j : ℕ) (b : B) :
    walk (Fav.chainPt enc) dec G e d j b = walk enc dec (fun x => G (.inl x)) e d j b := by
  induction j with
  | zero => rfl
  | succ j ih => rw [walk_succ, walk_succ, ih]; rfl

/-- An accepted PQSB-segwit spend verifies in `segwitBase`. -/
theorem segwit_flight_valid {W : Type} {E : ℕ} (Lw : ℕ) [NeZero (freeWidth Lw E)]
    (aux : ProbComp (Equiv.Perm (Fin E))) (N h c : ℕ) (ht : 0 < h + c) (chk : Checks W)
    (EnvOk : Script.Env → Prop) (henv : ∀ H w, EnvOk (chk.env H w)) (pub : Bytes)
    (lims : List ℕ) (hlims : lims.length = h)
    (ext : Script.Stack → (Fin (h + c) → Sel E) × (Fin (h + c) → Bytes))
    (hbridge : SegwitBridge EnvOk E h c ext) :
    ∀ H, ∀ k ∈ support ((segwitBase Lw aux N (h + c) ht).keygen H), ∀ w g,
      segwitFlight chk pub lims c H ((segwitBase Lw aux N (h + c) ht).pk k) w g →
      (segwitBase Lw aux N (h + c) ht).verify H ((segwitBase Lw aux N (h + c) ht).pk k)
        (ext g).1 (ext g).2 = true := by
  intro H k hk w g ⟨cs, hcs⟩
  have hp : ∀ e, ((segwitBase Lw aux N (h + c) ht).pk k e).val.length = 20 :=
    segwitChain_pk_length Lw aux H (mem_support_retry hk)
  have hv := hbridge (chk.env H w) (henv H w) _ pub lims hlims hp g cs hcs
  show (true && decide (Chain.Valid segwitLen (enc segwitTag) (dec segwitTag) H _ (ext g).1
    (ext g).2)) = true
  rw [Bool.true_and]
  exact decide_eq_true hv

/-- An accepted PQSB-legacy spend verifies in `legacyBase`, for a key with `KeyOk`. -/
theorem legacy_flight_valid {W A : Type} (L : Script.Legacy) (N Lw : ℕ) (n : Fin L.S → ℕ)
    [∀ j, NeZero (freeWidth Lw (n j))] (aux : ProbComp A) (cell : A → (j : Fin L.S) → Fin (n j))
    (t : ℕ) (ht : 0 < t) (chk : Checks W) (EnvOk : Script.Env → Prop)
    (henv : ∀ H w, EnvOk (chk.env H w)) (KeyOk : (Fin (L.S + L.K) → Bytes) → Prop)
    (pub : Bytes) (J : Fin L.K → Bytes)
    (ext : Script.Stack → (Fin t → Sel (L.S + L.K)) × (Fin t → Bytes))
    (hbridge : LegacyBridge L EnvOk KeyOk J t ext) :
    ∀ H, ∀ k ∈ support ((legacyBase L N Lw n aux cell t ht).keygen H),
      KeyOk ((legacyBase L N Lw n aux cell t ht).pk k) → ∀ w g,
      legacyFlight chk L pub J H ((legacyBase L N Lw n aux cell t ht).pk k) w g →
      (legacyBase L N Lw n aux cell t ht).verify H ((legacyBase L N Lw n aux cell t ht).pk k)
        (ext g).1 (ext g).2 = true := by
  intro H k hk hKey w g ⟨cs, hcs⟩
  have hp : ∀ e, ((legacyBase L N Lw n aux cell t ht).pk k e).val.length = 20 := by
    simp only [legacyBase, Redraw.deployedA, mem_support_bind_iff, mem_support_pure_iff] at hk
    obtain ⟨x, -, rfl⟩ := hk
    exact flight_legacy_pk_length L.S L.K H _
  have hv := hbridge (chk.env H w) (henv H w) pub _ hp hKey g cs hcs
  show (true && decide (ValidA (legacyLen L.S L.K) (enc (legacyTag L.S L.K))
    (dec (legacyTag L.S L.K)) (legacyAlias L.S L.K) H _ (ext g).1 (ext g).2)) = true
  rw [Bool.true_and]
  exact decide_eq_true hv

/-- An accepted spend of the Favilla KEY's lock verifies in `favillaBase`. -/
theorem favilla_flight_valid {W Mn I : Type} [Fintype Mn] [DecidableEq Mn] [Fintype I]
    [DecidableEq I] {E C : ℕ} (Lw : ℕ) [NeZero (freeWidth Lw E)]
    (cells : (I → Answer) → Fin E → Fin E) (ck : Fin (C + 1) → I) (mnemonic : ProbComp Mn)
    (h c : ℕ) (ht : 0 < h + c) (chk : Checks W) (EnvOk : Script.Env → Prop)
    (henv : ∀ H w, EnvOk (chk.env H w)) (lims : List ℕ) (hlims : lims.length = h)
    (ext : Script.Stack → (Fin (h + c) → Sel E) × (Fin (h + c) → Bytes))
    (hbridge : SegwitBridge EnvOk E h c ext) :
    ∀ G, ∀ v ∈ support ((favillaBase Lw cells ck mnemonic (h + c) ht).keygen G), ∀ w g,
      favillaFlight chk lims c G ((favillaBase Lw cells ck mnemonic (h + c) ht).pk v) w g →
      (favillaBase Lw cells ck mnemonic (h + c) ht).verify G
        ((favillaBase Lw cells ck mnemonic (h + c) ht).pk v) (ext g).1 (ext g).2 = true := by
  intro G v hv w g ⟨pub, cs, hcs⟩
  have hp : ∀ e, (v.key.2 e).val.length = 20 := favilla_pk_length Lw cells ck mnemonic G hv
  have hv' := hbridge (chk.env (fun x => G (.inl x)) w) (henv _ w) _ pub lims hlims hp g cs hcs
  show (true && decide (Chain.Valid segwitLen (Fav.chainPt (enc segwitTag)) (dec segwitTag) G
    v.key.2 (ext g).1 (ext g).2)) = true
  rw [Bool.true_and]
  refine decide_eq_true fun i => ⟨(hv' i).1, ?_⟩
  rw [flight_walk_chainPt]
  exact (hv' i).2

end Introspection.PQSB
