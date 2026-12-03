import SunWeightedEH.Induction
import SunWeightedEH.Central
import SunWeightedEH.Wide
import SunWeightedEH.Boundary

/-! # Reduction to the balanced boundary

The only premise left in this modular theorem concerns padded blocks on the boundary
with no majority label. It is discharged separately for the final result.
-/
namespace SunWeightedEH
open Finset
open scoped Classical in
theorem of_balanced_boundary.{v}
    (balanced : ∀ (F : Type v) [Field F] {n t : ℕ} (A : Finset F) (w : Fin n → F),
      (∀ i, w i ≠ 0) → 4 ≤ n → 0 < t → A.card = n+t → ringChar F ≠ n+1 →
      (t=1 ∨ (0 < ringChar F ∧ ringChar F ≤ A.card)) →
      (∀ c : F, 2*(univ.filter (fun i : Fin n ⊕ Fin t => Sum.elim w (fun _ => 0) i = c)).card ≤ n+t+1) →
      Bound A w) : Conjecture11.{v} := by
  classical
  intro F _ n hn A w hw hp
  apply induction_branches (F := F) ?_ (fun B v hv hn' hm ht hc => Wide.bound_wide B v hv hn' hm ht hc)
    (fun B v hv hm ht hn' hc hp' cap => Central.bound_central B v hv hm ht hn' hc hp' cap) n hn A w hw hp
  intro k t B v hv hk ht hm hh he
  by_cases H : ∃ c : F, k+t ≤ 2*(univ.filter (fun i : Fin k ⊕ Fin t => Sum.elim v (fun _ => 0) i = c)).card+1
  · obtain ⟨c,hc⟩ := H
    exact Boundary.bound_concentrated B v hv (by omega) ht hm c hc hh he
  · apply balanced F B v hv hk ht hm hh he
    intro c
    have h := not_exists.mp H c
    omega
end SunWeightedEH
#print axioms SunWeightedEH.of_balanced_boundary
