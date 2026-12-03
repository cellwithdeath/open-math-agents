import SunWeightedEH.Heavy
import SunWeightedEH.Large

/-! # Strong induction on arity

This proof isolates the three remaining independent geometric regimes so that they can be
checked separately before instantiating the conclusion. None of the regimes is an axiom.
-/
namespace SunWeightedEH
open Finset
variable {F : Type*} [Field F]

open scoped Classical in
/-- Boundary and two interior branch theorems suffice; the induction, translation of a heavy
weight and the cut at the correct saturation threshold are performed here. -/
theorem induction_branches
    (edge : ∀ {n t : ℕ} (A : Finset F) (w : Fin n → F), (∀ i, w i ≠ 0) → 4 ≤ n → 0 < t →
      A.card = n+t → ringChar F ≠ n+1 → (t=1 ∨ (0 < ringChar F ∧ ringChar F ≤ A.card)) → Bound A w)
    (wide : ∀ {n t : ℕ} (A : Finset F) (w : Fin n → F), (∀ i, w i ≠ 0) → 4 ≤ n → A.card=n+t →
      n-1 ≤ t → (n-1)*t+1 < ringChar F → Bound A w)
    (central : ∀ {n t : ℕ} (A : Finset F) (w : Fin n → F), (∀ i, w i ≠ 0) → A.card=n+t →
      2 ≤ t → t+2 ≤ n → n ≤ 3*t → A.card < ringChar F →
      (∀ c, (univ.filter (fun i => c = w i)).card ≤ t) → Bound A w)
    (n : ℕ) (hn : 0 < n) (A : Finset F) (w : Fin n → F) (hw : ∀ i, w i ≠ 0)
    (hp : ringChar F ≠ n+1) : Bound A w := by
  classical
  induction n using Nat.strong_induction_on generalizing A with
  | h n ih =>
    by_contra hbad
    obtain ⟨hn4,hmn,hp2,-⟩ := failure_shape A w hn hw hbad
    let t := A.card - n
    have hm : A.card = n+t := by dsimp [t]; omega
    have ht : 0 < t := by omega
    by_cases hb : t=1 ∨ (0 < ringChar F ∧ ringChar F ≤ A.card)
    · exact hbad (edge A w hw hn4 ht hm hp hb)
    have ht2 : 2 ≤ t := by omega
    have hpm : A.card < ringChar F := by omega
    have hsm : Smaller F n := fun k hk hk' B v hv hp' => ih k hk hk' B v hv hp'
    have high : (n-1)*t+1 < ringChar F := by
      by_contra! hlow
      obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
      exact hbad (previous_saturation A w hw (by omega) hm hpm (by simpa using hlow) hsm)
    by_cases hwide : n-1 ≤ t
    · exact hbad (wide A w hw hn4 hm hwide high)
    by_cases cap : ∀ c : F, (univ.filter (fun i => c=w i)).card ≤ t
    · by_cases hcen : n ≤ 3*t
      · exact hbad (central A w hw hm ht2 (by omega) hcen hpm cap)
      · exact hbad (Large.bound_large A w hw hm ht2 (by omega) high cap)
    · push Not at cap
      obtain ⟨c,hc⟩ := cap
      exact hbad (bound_of_heavy A w hw hm ht2 hpm hsm c hc)
end SunWeightedEH
#print axioms SunWeightedEH.induction_branches
