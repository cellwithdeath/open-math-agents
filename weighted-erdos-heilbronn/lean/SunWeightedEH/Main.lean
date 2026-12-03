import Mathlib.Data.Set.Card
import SunWeightedEH.Assembly
import SunWeightedEH.Balanced

/-! # Sun's linear extension of the Erdős–Heilbronn conjecture

Sun–Zhao, arXiv:0810.0467v7, Conjecture 1.1, equation (1.1).
-/
namespace SunWeightedEH
/-- Conjecture 1.1 in every universe, over arbitrary fields. -/
theorem conjecture11.{u} : Conjecture11.{u} := by
  apply of_balanced_boundary
  intro F inst n t A w hw hn ht hm hp hedge hcap
  exact Balanced.bound_balanced A w hw (by omega) ht hm hcap hp hedge

/-- Paper-facing statement: tuples have values in `A`, distinct slots get distinct values,
and the conclusion counts the elements of the resulting set (not tuples). The integer
subtraction is intentional even when `A.card < n`. -/
theorem conjecture11_explicit {F : Type*} [Field F] (n : ℕ) (hn : 0 < n)
    (A : Finset F) (w : Fin n → F) (hw : ∀ i, w i ≠ 0) (hp : ringChar F ≠ n+1) :
    let B : Set F := {z | ∃ x : Fin n → F, (∀ i, x i ∈ A) ∧ Function.Injective x ∧
      ∑ i, w i * x i = z}
    let b : ℤ := n * ((A.card : ℤ) - n) + 1
    (if ringChar F = 0 then b else min ((ringChar F : ℤ) - penalty w) b) ≤ (B.ncard : ℤ) := by
  classical
  have hs : {z : F | ∃ x : Fin n → F, (∀ i, x i ∈ A) ∧ Function.Injective x ∧
      ∑ i, w i * x i = z} = (sums A w : Set F) := by
    ext z
    change (∃ x : Fin n → F, (∀ i, x i ∈ A) ∧ Function.Injective x ∧ _) ↔ z ∈ sums A w
    rw [mem_sums]
    constructor
    · rintro ⟨x,hA,hx,hz⟩
      exact ⟨⟨fun i => ⟨x i,hA i⟩, fun _ _ h => hx (congrArg Subtype.val h)⟩,hz⟩
    · rintro ⟨e,he⟩
      exact ⟨fun i => (e i : F),fun i => (e i).property,Subtype.val_injective.comp e.injective,he⟩
  dsimp only
  rw [hs,Set.ncard_coe_finset]
  exact conjecture11 F n hn A w hw hp
/-- The exceptional coefficient condition explicitly reads `a₁ + a₂ = 0` when `n=2`. -/
theorem penalty_two {F : Type*} [Field F] (w : Fin 2 → F) [Decidable (w 0 + w 1 = 0)] :
    penalty w = (if w 0 + w 1 = 0 then 1 else 0) := by
  classical
  simp [penalty, Fin.sum_univ_two]
end SunWeightedEH
#print SunWeightedEH.Conjecture11
#print axioms SunWeightedEH.conjecture11
#print axioms SunWeightedEH.conjecture11_explicit
