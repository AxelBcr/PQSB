import Introspection.Compose.SegwitFlight

/-! The Favilla KEY's signer that stops, step 1: strategies with another output, the
    adversaries that see the stop (`AbortTree`) and the signer `signAbort` with its events.
    Used by `FavillaAbort.lean`. -/
namespace Introspection.Script
open OracleComp OracleSpec Malleable
open scoped ENNReal

variable {X V K P N S M R W G L α β : Type} {t : ℕ}

/-! ## Strategies with another output -/

namespace Strategy

/-- The strategy `s` with its output passed through `f`. -/
def mapOut (f : α → β) : Strategy X V L W α → Strategy X V L W β
  | .done out => .done (f out)
  | .chal l next => .chal l fun w => mapOut f (next w)
  | .hash x next => .hash x fun v => mapOut f (next v)

theorem run_mapOut (f : α → β) (H : X → V) (chal : L → W) (s : Strategy X V L W α) :
    (s.mapOut f).run H chal = f (s.run H chal) := by
  induction s with
  | done out => rfl
  | chal l next ih => exact ih (chal l)
  | hash x next ih => exact ih (H x)

theorem labels_mapOut (f : α → β) (H : X → V) (chal : L → W) (s : Strategy X V L W α) :
    (s.mapOut f).labels H chal = s.labels H chal := by
  induction s with
  | done out => rfl
  | chal l next ih => simp only [mapOut, labels, ih]
  | hash x next ih => exact ih (H x)

theorem within_mapOut (f : α → β) {leaf : α → ℕ → Prop} {leaf' : β → ℕ → Prop}
    (hf : ∀ out q, leaf out q → leaf' (f out) q) {s : Strategy X V L W α} {q : ℕ}
    (h : s.Within leaf q) : (s.mapOut f).Within leaf' q := by
  induction h with
  | done out q hl => exact .done _ _ (hf out q hl)
  | chal l next q _ ih => exact .chal _ _ _ ih
  | hash x next q _ ih => exact .hash _ _ _ ih

theorem hashWithin_mapOut (f : α → β) {leaf : α → ℕ → Prop} {leaf' : β → ℕ → Prop}
    (hf : ∀ out q, leaf out q → leaf' (f out) q) {s : Strategy X V L W α} {q : ℕ}
    (h : s.HashWithin leaf q) : (s.mapOut f).HashWithin leaf' q := by
  induction h with
  | done out q hl => exact .done _ _ (hf out q hl)
  | chal l next q _ ih => exact .chal _ _ _ ih
  | hash x next q _ ih => exact .hash _ _ _ ih

end Strategy

/-! ## Adversaries that see the stop -/

/-- The end of the first phase of an adversary of a signer that may stop: its output, or its
    single signing request with the strategy that continues from the reply, `none` when the
    signer stopped and `some r` when it replied `r` (`r = none` when it gave up). -/
inductive AbortMove (X V M R W G : Type) where
  | output (m : M) (ρ : R) (g : G)
  | request (m : M) (next : Option (Option (R × G)) → Strategy X V (M × R) W (M × R × G))

/-- A deterministic one-time adversary of a signer that may stop. -/
abbrev AbortTree (X V M R W G : Type) := Strategy X V (M × R) W (AbortMove X V M R W G)

/-- The budget of the second phase: at most `q` queries to `chal`, for every reply. -/
def AbortMove.Within : AbortMove X V M R W G → ℕ → Prop
  | .output _ _ _, _ => True
  | .request _ next, q => ∀ r, (next r).Within (fun _ _ => True) q

/-- The budget of the second phase: at most `q` queries to `H`, for every reply. -/
def AbortMove.HashWithin : AbortMove X V M R W G → ℕ → Prop
  | .output _ _ _, _ => True
  | .request _ next, q => ∀ r, (next r).HashWithin (fun _ _ => True) q

/-- At most `q` queries to `chal` on every path, both phases together. -/
def AbortTree.Within (a : AbortTree X V M R W G) (q : ℕ) : Prop :=
  Strategy.Within AbortMove.Within a q

/-- At most `q` queries to `H` on every path, both phases together. -/
def AbortTree.HashWithin (a : AbortTree X V M R W G) (q : ℕ) : Prop :=
  Strategy.HashWithin AbortMove.HashWithin a q

/-- The move for a signer that never stops: the reply `r` is passed on as `some r`. -/
def AbortMove.toMove : AbortMove X V M R W G → Move X V M R W G
  | .output m ρ g => .output m ρ g
  | .request m next => .request m fun r => next (some r)

/-- The adversary `a` against a signer that never stops. -/
def AbortTree.toTree (a : AbortTree X V M R W G) : Tree X V M R W G :=
  a.mapOut AbortMove.toMove

theorem AbortTree.toTree_within {a : AbortTree X V M R W G} {q : ℕ} (h : a.Within q) :
    a.toTree.Within q :=
  Strategy.within_mapOut _ (fun m q hm => by
    cases m with
    | output => trivial
    | request m next => exact fun r => hm (some r)) h

theorem AbortTree.toTree_hashWithin {a : AbortTree X V M R W G} {q : ℕ} (h : a.HashWithin q) :
    a.toTree.HashWithin q :=
  Strategy.hashWithin_mapOut _ (fun m q hm => by
    cases m with
    | output => trivial
    | request m next => exact fun r => hm (some r)) h

namespace Construction
variable (c : Construction X V K P N S t W G)

/-! ## The signer that stops -/

/-- The signer of `sign` that stops at the released round when `ab` holds at its challenge
    and payload: the reply is `none` (the stop), `some none` when every round failed, and
    `some (some (ρ, g))` for a released payload `g` with the nonce `ρ`. -/
def signAbort (ab : K → W → G → Bool) (H : X → V) (chal : M × R → W) (k : K) (m : M)
    {T : ℕ} (ρs : Fin T → R) : Option (Option (R × G)) :=
  match c.rounds H k (List.ofFn fun j => (ρs j, chal (m, ρs j))) with
  | none => some none
  | some (ρ, g, w) => if ab k w g then none else some (some (ρ, g))

/-- `flightWins` with the signer that stops. -/
def flightWinsAbort (ab : K → W → G → Bool) (Acc : (X → V) → P → W → G → Prop) (H : X → V)
    (chal : M × R → W) (k : K) {T : ℕ} (ρs : Fin T → R) (a : AbortTree X V M R W G) : Prop :=
  match a.run H chal with
  | .output m ρ g => Acc H (c.base.pk k) (chal (m, ρ)) g
  | .request m next =>
    let out := (next (c.signAbort ab H chal k m ρs)).run H chal
    out.1 ≠ m ∧ Acc H (c.base.pk k) (chal (out.1, out.2.1)) out.2.2

/-- The signer stops at the released round of the request of `a`. -/
def aborted (ab : K → W → G → Bool) (H : X → V) (chal : M × R → W) (k : K) {T : ℕ}
    (ρs : Fin T → R) (a : Tree X V M R W G) : Prop :=
  match a.run H chal with
  | .output _ _ _ => False
  | .request m _ => ∃ ρ g w,
    c.rounds H k (List.ofFn fun j => (ρs j, chal (m, ρs j))) = some (ρ, g, w) ∧ ab k w g = true

/-- The search succeeds at the challenge `w` with a payload at which the signer stops. -/
def abortsAt (ab : K → W → G → Bool) (H : X → V) (k : K) (w : W) : Prop :=
  ∃ g, c.search H k w = some g ∧ ab k w g = true

/-- The signer would stop at the label `(m, ρ)` of the request message `m` of `a`. -/
def abortsLabel (ab : K → W → G → Bool) (H : X → V) (k : K) (a : Tree X V M R W G)
    (chal : M × R → W) (ρ : R) : Prop :=
  match a.run H chal with
  | .output _ _ _ => False
  | .request m _ => c.abortsAt ab H k (chal (m, ρ))

/-- `abortsLabel` at a label that the first phase of `a` did not query. -/
def abortsFresh (ab : K → W → G → Bool) (H : X → V) (k : K) (a : Tree X V M R W G)
    (chal : M × R → W) (ρ : R) : Prop :=
  match a.run H chal with
  | .output _ _ _ => False
  | .request m _ => (∀ l ∈ a.labels H chal, l ≠ (m, ρ)) ∧ c.abortsAt ab H k (chal (m, ρ))

/-- The first phase of `a` queried the label `(m, ρ)` of its request message `m`. -/
def labelHit (H : X → V) (a : Tree X V M R W G) (chal : M × R → W) (ρ : R) : Prop :=
  match a.run H chal with
  | .output _ _ _ => False
  | .request m _ => ∃ l ∈ a.labels H chal, l = (m, ρ)

end Construction
end Introspection.Script
