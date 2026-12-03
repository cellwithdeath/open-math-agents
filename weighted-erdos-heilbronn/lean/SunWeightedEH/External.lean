import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Group.Pointwise.Finset.BigOperators
import Mathlib.Algebra.Ring.CharZero
import Mathlib.Combinatorics.Additive.CauchyDavenport

/-! # Field Cauchy–Davenport for the block sums in Sun's linear Erdős–Heilbronn problem

Sun–Zhao, *Linear extension of the Erdős–Heilbronn conjecture*, introduction.
We specialize mathlib's arbitrary-group inequality, not its prime-field corollary.
-/

namespace SunWeightedEH

open scoped Pointwise

variable {F : Type*} [Field F]

/-- All nonzero elements in the additive group of a positive-characteristic field have
order at least `p`, and `1` attains this bound. -/
theorem field_minOrder_posChar {p : ℕ} [CharP F p] (hp : 0 < p) :
    AddMonoid.minOrder F = (p : ENat) := by
  apply le_antisymm
  · have h₁ : addOrderOf (1 : F) = p := CharP.eq F (CharP.addOrderOf_one F) inferInstance
    have hfin : IsOfFinAddOrder (1 : F) := addOrderOf_pos_iff.mp (h₁ ▸ hp)
    simpa only [h₁] using AddMonoid.minOrder_le_addOrderOf (one_ne_zero : (1 : F) ≠ 0) hfin
  · refine AddMonoid.le_minOrder.mpr fun x hx hfin => ?_
    have hxord := addOrderOf_nsmul_eq_zero x
    rw [nsmul_eq_mul] at hxord
    exact Nat.cast_le.mpr (Nat.le_of_dvd hfin.addOrderOf_pos
      ((CharP.cast_eq_zero_iff F p _).mp ((mul_eq_zero.mp hxord).resolve_right hx)))

variable [DecidableEq F] {A B : Finset F}

/-- In any field of positive characteristic the saturation threshold is the characteristic,
not the cardinality of the field. -/
theorem field_cauchy_davenport_posChar {p : ℕ} [CharP F p] (hp : 0 < p)
    (hA : A.Nonempty) (hB : B.Nonempty) :
    min p (A.card + B.card - 1) ≤ (A + B).card := by
  simpa only [field_minOrder_posChar hp, min_le_iff, Nat.cast_le]
    using cauchy_davenport_minOrder_add hA hB

/-- Over any field of characteristic zero there is no saturation cutoff. -/
theorem field_cauchy_davenport_charZero [CharZero F] (hA : A.Nonempty) (hB : B.Nonempty) :
    A.card + B.card - 1 ≤ (A + B).card :=
  cauchy_davenport_of_isAddTorsionFree hA hB

/-- Combine independent block contributions with prescribed gains, up to `p` values.
No ordering of the blocks or finiteness assumption on the ambient field is needed. -/
theorem field_cauchy_davenport_blocks_posChar {p : ℕ} [CharP F p] (hp : 0 < p)
    {ι : Type*} (s : Finset ι) (B : ι → Finset F) (g : ι → ℕ)
    (hg : ∀ i ∈ s, g i + 1 ≤ (B i).card) :
    min p ((∑ i ∈ s, g i) + 1) ≤ (∑ i ∈ s, B i).card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hbi := hg i (Finset.mem_insert_self ..)
    have hs := ih (fun j hj => hg j (Finset.mem_insert_of_mem hj))
    have h₁ : (B i).Nonempty := Finset.card_pos.mp (by omega)
    have h₂ : (∑ j ∈ s, B j).Nonempty := Finset.card_pos.mp (by omega)
    have h := field_cauchy_davenport_posChar hp h₁ h₂
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    omega

/-- Combine independent block contributions with prescribed gains in characteristic zero. -/
theorem field_cauchy_davenport_blocks_charZero [CharZero F] {ι : Type*} (s : Finset ι)
    (B : ι → Finset F) (g : ι → ℕ) (hg : ∀ i ∈ s, g i + 1 ≤ (B i).card) :
    (∑ i ∈ s, g i) + 1 ≤ (∑ i ∈ s, B i).card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hbi := hg i (Finset.mem_insert_self ..)
    have hs := ih (fun j hj => hg j (Finset.mem_insert_of_mem hj))
    have h₁ : (B i).Nonempty := Finset.card_pos.mp (by omega)
    have h₂ : (∑ j ∈ s, B j).Nonempty := Finset.card_pos.mp (by omega)
    have h := field_cauchy_davenport_charZero h₁ h₂
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    omega

end SunWeightedEH

#print axioms SunWeightedEH.field_cauchy_davenport_posChar
#print axioms SunWeightedEH.field_cauchy_davenport_charZero

#print axioms SunWeightedEH.field_cauchy_davenport_blocks_posChar
#print axioms SunWeightedEH.field_cauchy_davenport_blocks_charZero
