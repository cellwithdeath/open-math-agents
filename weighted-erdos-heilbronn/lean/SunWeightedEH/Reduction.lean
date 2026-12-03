import SunWeightedEH.Subcritical
import SunWeightedEH.Binary
import SunWeightedEH.Three

/-! # Least-arity reductions for Sun–Zhao

These lemmas use the actual restricted sumset, not an abstract cardinality function.
-/
namespace SunWeightedEH
open Finset
noncomputable section
variable {F : Type*} [Field F]

/-- Claim restricted to arities strictly below `n`, within a fixed field. -/
def Smaller (F : Type*) [Field F] (n : ℕ) : Prop :=
  ∀ k < n, 0 < k → ∀ (A : Finset F) (w : Fin k → F),
    (∀ i, w i ≠ 0) → ringChar F ≠ k+1 → Bound A w

/-- Fixing the first input rules out `(n-1)t+1 ≥ p` in a least-arity failure. -/
theorem previous_saturation {n t : ℕ} (A : Finset F) (w : Fin (n+1) → F)
    (hw : ∀ i, w i ≠ 0) (hn : 3 ≤ n) (hm : A.card = n+1+t) (hp : A.card < ringChar F)
    (hs : ringChar F ≤ n*t+1) (ih : Smaller F (n+1)) : Bound A w := by
  classical
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < A.card by omega)
  let v (i : Fin n) := w i.succ
  have hb := ih n (by omega) (by omega) (A.erase x) v (fun i => hw _) (by omega)
  have hh := card_fix_first A w x hx
  have hcard : (A.erase x).card = n+t := by rw [card_erase_of_mem hx,hm]; omega
  have hpen : penalty v = 0 := by simp [penalty,show n ≠ 2 by omega]
  have hpos : ringChar F ≠ 0 := by omega
  have hhs : (ringChar F : ℤ) ≤ (n : ℤ)*t+1 := by exact_mod_cast hs
  unfold Bound lower at hb
  simp only [if_neg hpos,hpen,sub_zero,hcard,Nat.cast_add,add_sub_cancel_left,min_eq_left hhs] at hb
  have h0 := lower_le_char A w hpos
  have := penalty_nonneg w
  unfold Bound
  change (sums (A.erase x) v).card ≤ (sums A w).card at hh
  omega

/-- One implication collects all elementary and small-arity cases, and leaves the two genuine
positive-characteristic regimes distinct. This is a theorem about necessary conditions for a
failure, not a proof that such a failure exists. -/
theorem failure_shape {n : ℕ} (A : Finset F) (w : Fin n → F) (hn : 0 < n)
    (hw : ∀ i, w i ≠ 0) (bad : ¬ Bound A w) :
    4 ≤ n ∧ n < A.card ∧ 2 < ringChar F ∧ A.card < n-1 + ringChar F := by
  have Hm : n < A.card := lt_of_not_ge (fun h => bad (bound_of_card_le_arity A w h))
  have Hc : ringChar F ≠ 0 := fun h => bad (bound_char_zero A w hw h)
  have Hn : 4 ≤ n := by
    by_contra! h
    rcases (show n = 1 ∨ n = 2 ∨ n = 3 by omega) with rfl|rfl|rfl
    · exact bad (bound_one A w (hw 0))
    · exact bad (bound_two A w hw)
    · exact bad (bound_three A w hw)
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have H2 : ringChar F ≠ 2 := fun h => bad (bound_char_two A w hw h)
  have H1 : ringChar F ≠ 1 := by
    intro h
    have hz := (ringChar.spec F 1).mpr (by simp [h])
    simp at hz
  have Hs : ¬ k + ringChar F ≤ A.card := fun h => bad (bound_of_many_inputs A w hw Hc h)
  exact ⟨Hn,Hm,by omega,by omega⟩
end
end SunWeightedEH
#print axioms SunWeightedEH.previous_saturation
#print axioms SunWeightedEH.failure_shape
