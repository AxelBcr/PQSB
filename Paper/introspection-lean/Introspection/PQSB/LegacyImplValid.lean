import Introspection.PQSB.LegacyImplGame

/-! The openings of Lemma impl's certificate are openings that the chain game counts.

    * `op0_valid`: slot 0's opening, a scalar entry of vector 0 at depth 0, one SHA1 link.
    * `cert_valid`: in the order of `Legacy.certList`, a scalar opening at depth 0 (one SHA1
      link to `C^s_e`, `e < S`); the list openings of slot `i` at depth `i - 1`, whose
      `3 - (i - 1)` links are `Open_i` (`openHash`: SHA256, SHA256, RIPEMD160 from depth 0;
      HASH160 is SHA256 then RIPEMD160); the alias pair, `(S + e, 3)` with `SHA1(Σ) = C_e`
      (`legacy_aliasOpen`).

    Plan of the proofs. Unfold `CertOK` and `certList` slot by slot along the same `target`
    (the `match` of `SlotOK` and of `slotList` agree), `zip_map` for the list openings and
    the equality of the two mapped lists of `OrdOK`; `walk` as in `ScriptAtRest.walk_segwit`. -/
namespace Introspection.PQSB.Script
open Impl Introspection.Malleable.Chain

namespace Legacy
variable (L : Legacy)

/-- A scalar entry has one SHA1 link: its opening is a SHA1 preimage of its commitment. -/
private theorem validOp_scalar {H : Point → Answer} {p : Fin (L.S + L.K) → Bytes} {e : ℕ}
    (he : e < L.S) {σ : Bytes} (h : sha1 H σ = L.pAt p e) : L.ValidOp H p ((e, 0), σ) := by
  have hx : e < L.S + L.K := by omega
  have hl : legacyLen L.S L.K ⟨e, hx⟩ = 1 := by simp [legacyLen, he]
  refine ⟨hx, Or.inl ⟨?_, ?_⟩⟩
  · dsimp only
    omega
  · dsimp only
    rw [hl]
    simpa [walk, enc, dec, legacyTag, he, sha1, read, pAt, hx] using h

/-- A list entry has three links: from depth `i - 1`, the last `3 - (i - 1)` links are
    `Open_i`. -/
private theorem walk_list {H : Point → Answer} {a i : ℕ} (hi : 1 ≤ i) (hi3 : i ≤ 3)
    (hx : L.S + a < L.S + L.K) (b : Bytes) :
    walk (enc (legacyTag L.S L.K)) (dec (legacyTag L.S L.K)) H ⟨L.S + a, hx⟩ (i - 1)
      (3 - (i - 1)) b = openHash H i b := by
  interval_cases i <;>
    simp [walk, enc, dec, legacyTag, openHash, hash160, ripemd160, sha256, read]

/-- The list openings of slot `i` (1 to 3) are valid at depth `i - 1`. -/
private theorem validOp_list {H : Point → Answer} {p : Fin (L.S + L.K) → Bytes} {i a : ℕ}
    (hi : 1 ≤ i) (hi3 : i ≤ 3) (ha : a < L.K) {b : Bytes}
    (h : openHash H i b = L.pAt p (L.S + a)) : L.ValidOp H p ((L.S + a, i - 1), b) := by
  have hx : L.S + a < L.S + L.K := by omega
  have hl : legacyLen L.S L.K ⟨L.S + a, hx⟩ = 3 := by simp [legacyLen]
  refine ⟨hx, Or.inl ⟨?_, ?_⟩⟩
  · dsimp only
    omega
  · dsimp only
    rw [hl, L.walk_list hi hi3 hx b, h]
    simp [pAt, hx]

/-- The alias pair: `SHA1(σ) = C_e` for a list entry `e`, at the depth 3 of its commitment. -/
private theorem validOp_alias {H : Point → Answer} {p : Fin (L.S + L.K) → Bytes} {e : ℕ}
    (he : e < L.K) {σ : Bytes} (h : sha1 H σ = L.pAt p (L.S + e)) :
    L.ValidOp H p ((L.S + e, 3), σ) := by
  have hx : L.S + e < L.S + L.K := by omega
  have hl : legacyLen L.S L.K ⟨L.S + e, hx⟩ = 3 := by simp [legacyLen]
  refine ⟨hx, Or.inr ?_⟩
  have := legacy_aliasOpen L.S L.K H p ⟨L.S + e, hx⟩ (by simp) σ
    (by simpa [sha1, read, pAt, hx] using h)
  rwa [hl] at this

/-- Zipping two lists whose images agree pairs elements with equal images. -/
private theorem zip_map {α β γ : Type} (f : β → γ) (g : α → γ) :
    ∀ (l' : List α) (l : List β), l.map f = l'.map g → ∀ a b, (a, b) ∈ l'.zip l → f b = g a
  | [], _, _, _, _, hab => by simp at hab
  | _ :: _, [], _, _, _, hab => by simp at hab
  | a' :: l', b' :: l, h, a, b, hab => by
    simp only [List.map_cons, List.cons.injEq] at h
    simp only [List.zip_cons_cons, List.mem_cons, Prod.mk.injEq] at hab
    rcases hab with ⟨rfl, rfl⟩ | hab
    · exact h.1
    · exact zip_map f g l' l h.2 a b hab

private theorem off_le {b : ℕ} (hb : b ≤ 4) : L.off b ≤ L.S := by
  interval_cases b <;> simp [off, Ni, Legacy.S, List.range_succ] <;> omega

/-- The scalar entries of vectors 1 to `i` are scalar entries. -/
private theorem vecs_lt {i e : ℕ} (hi : i ≤ 3) (he : e ∈ L.vecs 1 (i + 1)) : e < L.S := by
  have := L.off_le (b := i + 1) (by omega)
  simp only [vecs, List.mem_map, List.mem_range] at he
  obtain ⟨m, hm, rfl⟩ := he
  omega

/-- The openings of slot `i` are valid when the slot's checks hold and its continuation's
    openings are. -/
private theorem slot_valid {p : Fin (L.S + L.K) → Bytes} {J : Fin L.K → Bytes} {env : Env}
    {w : Stack} {i pc : ℕ} (hi : 1 ≤ i) (hi3 : i ≤ 3) {st : XState} {k : XState → Prop}
    {k' : XState → List ((ℕ × ℕ) × Bytes)} (h : L.SlotOK p J env w i pc st k)
    (hk : ∀ st', k st' → ∀ x ∈ k' st', L.ValidOp env.H p x) :
    ∀ x ∈ L.slotList w i st k', L.ValidOp env.H p x := by
  intro x hx
  unfold SlotOK at h
  unfold slotList at hx
  -- the junk case closes here: `h` reduces to `False`
  rcases hT : L.target w st i with e | ⟨j, e⟩ | _ <;> rw [hT] at h hx <;> simp only at h hx
  · rw [List.mem_singleton] at hx
    subst hx
    exact L.validOp_alias h.1 h.2
  · obtain ⟨⟨he, hs, -, hes, -, hop, -⟩, hn⟩ := h
    rcases List.mem_append.mp hx with hx | hx
    · rcases List.mem_cons.mp hx with rfl | hx
      · exact L.validOp_scalar (L.vecs_lt (by omega) he) hs
      · obtain ⟨⟨a, b⟩, hab, rfl⟩ := List.mem_map.mp hx
        refine L.validOp_list hi hi3 (hes a (List.of_mem_zip hab).1).1 ?_
        exact zip_map (openHash env.H i) (fun x => L.pAt p (L.S + x)) _ _
          (by rw [List.map_map]; exact hop) a b hab
    · exact hk _ hn x hx

/-- Slot 0's opening is valid. -/
theorem op0_valid (hL : L.Ok) (pub : Bytes) (p : Fin (L.S + L.K) → Bytes) (env : Env)
    (w : Stack) (h : L.Slot0OK pub p env w) : L.ValidOp env.H p (L.op0 w) := by
  have h0 := hL.N_pos 0
  have hN : L.Ni 0 = L.N 0 := rfl
  have hj : L.j0 w < L.S := by
    unfold j0 Legacy.S
    omega
  exact L.validOp_scalar hj h.2.2.1

/-- Every opening of the certificate is valid. -/
theorem cert_valid (hL : L.Ok) (pub : Bytes) (J : Fin L.K → Bytes) (p : Fin (L.S + L.K) → Bytes)
    (env : Env) (w : Stack) (h : L.CertOK pub J p env w) :
    ∀ x ∈ L.op0 w :: L.certList w, L.ValidOp env.H p x := by
  obtain ⟨h0, h1⟩ := h
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx
  · exact L.op0_valid hL pub p env w h0
  · unfold certList at hx
    exact L.slot_valid (by omega) (by omega) h1
      (fun _ h2 => L.slot_valid (by omega) (by omega) h2
        (fun _ h3 => L.slot_valid (by omega) (by omega) h3 (fun _ _ x hx => by simp at hx))) x hx

end Legacy

end Introspection.PQSB.Script
