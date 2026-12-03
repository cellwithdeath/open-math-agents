import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Tactic.Ring

/-! # Lowest homogeneous part of a translated Vandermonde

At any tuple of weights the lowest part is the product of the equal-weight differences
in the variables times the product of the unequal-weight differences in the weights.
-/
namespace SunWeightedEH.Lowest
open Finset MvPolynomial
open scoped BigOperators
noncomputable section
variable {F : Type*} [Field F] {h : ℕ}

/-- Multiplying a homogeneous polynomial by any polynomial with nonzero constant term
preserves every support monomial of the original degree. -/
lemma coeff_mul_at_lowest {I : Type*} (H Q : MvPolynomial I F) (m : I →₀ ℕ)
    (hom : H.IsHomogeneous m.degree) : coeff m (H * Q) = coeff m H * coeff 0 Q := by
  classical
  rw [coeff_mul]
  apply (sum_eq_single (m,0) ?_ ?_).trans rfl
  · rintro ⟨a,b⟩ hab hne
    obtain hab := mem_antidiagonal.mp hab
    have h : a.degree ≠ m.degree := by
      intro he
      have hd : a.degree + b.degree = m.degree := (map_add Finsupp.degree a b).symm.trans (congrArg (fun z : I →₀ ℕ => z.degree) hab)
      rw [he] at hd
      have hb := (Finsupp.degree_eq_zero_iff b).mp (show b.degree = 0 by omega)
      subst b
      simp_all
    rw [hom.coeff_eq_zero h,zero_mul]
  · simp

def pairs (h : ℕ) : Finset (Fin h × Fin h) := univ.filter (fun p => p.1 < p.2)

lemma card_pairs : (pairs h).card = ∑ i : Fin h, i.val := by
  have hf : (pairs h).card = ∑ _p ∈ pairs h, 1 := by simp
  rw [hf, sum_finset_product_right (pairs h) univ (fun j => Iio j) (by simp [pairs])]
  simp [Fin.card_Iio]

/-- Number of unordered pairs with distinct weights. -/
def unlike (w : Fin h → F) : ℕ := by classical exact ((pairs h).filter (fun p => w p.2 ≠ w p.1)).card

theorem exists_lowest (w : Fin h → F) : ∃ m : Fin h →₀ ℕ,
    m.degree + unlike w = ∑ i : Fin h, i.val ∧
    coeff m (Matrix.vandermonde (fun i => (X i : MvPolynomial (Fin h) F) + C (w i))).det ≠ 0 := by
  classical
  let s := pairs h
  let good (p : Fin h × Fin h) := w p.2 = w p.1
  let L (p : Fin h × Fin h) : MvPolynomial (Fin h) F := X p.2 - X p.1
  let fac (p : Fin h × Fin h) := L p + C (w p.2 - w p.1)
  let H := ∏ p ∈ s.filter good, L p
  let Q := ∏ p ∈ s.filter (fun p => ¬good p), fac p
  have deteq : (Matrix.vandermonde (fun i => (X i : MvPolynomial (Fin h) F) + C (w i))).det = H*Q := by
    rw [Matrix.det_vandermonde]
    calc
      _ = ∏ p ∈ s, fac p := by
        rw [prod_finset_product s univ (fun i => Ioi i) (by simp [s,pairs])]
        apply prod_congr rfl; intro i _; apply prod_congr rfl; intro j _
        simp only [fac,L,map_sub]; ring
      _ = _ := by
        dsimp [H,Q]
        rw [← prod_filter_mul_prod_filter_not s good fac]
        congr 1
        apply prod_congr rfl; intro i hi
        simp [fac,show w i.2 = w i.1 from (mem_filter.mp hi).2]
  have hhom : H.IsHomogeneous (s.filter good).card := by
    simpa [H] using IsHomogeneous.prod (s.filter good) L (fun _ => 1)
      (fun p _ => (isHomogeneous_X (R := F) p.2).sub (isHomogeneous_X F p.1))
  have hH : H ≠ 0 := by
    apply prod_ne_zero_iff.mpr; intro p hp
    have hlt : p.1 < p.2 := (mem_filter.mp (mem_filter.mp hp).1).2
    exact sub_ne_zero.mpr (MvPolynomial.X_injective.ne hlt.ne')
  have hQ : coeff 0 Q ≠ 0 := by
    change constantCoeff Q ≠ 0
    dsimp [Q]; rw [map_prod]
    apply prod_ne_zero_iff.mpr; intro p hp
    simpa [fac,L] using sub_ne_zero.mpr (show w p.2 ≠ w p.1 from (mem_filter.mp hp).2)
  obtain ⟨m,hm⟩ := exists_coeff_ne_zero hH
  have hdeg : m.degree = (s.filter good).card := by
    by_contra h; exact hm (hhom.coeff_eq_zero h)
  refine ⟨m, ?_, ?_⟩
  · rw [hdeg, ← card_pairs]; exact card_filter_add_card_filter_not good
  · rw [deteq, coeff_mul_at_lowest H Q m (hdeg ▸ hhom)]
    exact mul_ne_zero hm hQ

end
end SunWeightedEH.Lowest
#print axioms SunWeightedEH.Lowest.exists_lowest
