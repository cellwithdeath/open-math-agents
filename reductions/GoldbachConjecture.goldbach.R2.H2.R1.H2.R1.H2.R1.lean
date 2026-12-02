import OMAReductions.R_GoldbachConjecture_goldbach_R2_H2_R1_H2_R1
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
/-! # A two-input reduction for the scalar Goldbach theta error

This file proves the odd squarefree divisor weight estimate and leaves only an explicit theta estimate and a bounded finite-range check. -/


-- Reduction GoldbachConjecture.goldbach.R2.H2.R1.H2.R1.H2.R1 of step GoldbachConjecture.goldbach.R2.H2.R1.H2.R1.H2
-- Credit: @cellwithdeath
-- Contributors: ALing and Codex
-- The finite certificate, Euler product and published Dusart input are documented
-- in upstream PR 174324, comment 7358985652. This file is a reduction, not a proof of its inputs.

namespace GoldbachScalar

/-- Cutoff arithmetic; accounts for both integer square roots and division. -/
theorem cutoff_pow {n : ℕ} (hn : 3594641 ≤ n) :
    (Nat.sqrt (n / Nat.sqrt (Nat.sqrt n))) ^ 5 ≤ n ^ 2 := by
  let k := Nat.sqrt (Nat.sqrt n)
  let d := Nat.sqrt (n / k)
  change d ^ 5 ≤ n ^ 2
  have hk : 16 ≤ k := by
    dsimp [k]; apply Nat.le_sqrt.mpr; apply Nat.le_sqrt.mpr; omega
  have h1 := Nat.lt_succ_sqrt' n
  have h2 := Nat.lt_succ_sqrt' (Nat.sqrt n)
  change Nat.sqrt n < (k+1)^2 at h2
  have h3 : n ≤ (k+1)^4 := calc
    n ≤ (Nat.sqrt n + 1)^2 := Nat.le_of_lt h1
    _ ≤ ((k+1)^2)^2 := Nat.pow_le_pow_left (by omega) _
    _ = _ := by ring
  have h4 : n ≤ k^5 := calc
    n ≤ (k+1)^4 := h3
    _ ≤ (2*k)^4 := Nat.pow_le_pow_left (by omega) _
    _ = 16*k^4 := by ring
    _ ≤ k*k^4 := Nat.mul_le_mul_right _ hk
    _ = k^5 := by ring
  have hd : d^2*k ≤ n := le_trans (Nat.mul_le_mul_right k (Nat.sqrt_le' (n/k))) (Nat.div_mul_le_self n k)
  have hh : (d^5)^2 * n ≤ (n^2)^2 * n := calc
    (d^5)^2*n ≤ (d^5)^2*k^5 := Nat.mul_le_mul_left _ h4
    _ = (d^2*k)^5 := by ring
    _ ≤ n^5 := Nat.pow_le_pow_left hd _
    _ = _ := by ring
  have h : (d^5)^2 ≤ (n^2)^2 := Nat.le_of_mul_le_mul_right hh (by omega)
  by_contra! hnot
  nlinarith [Nat.mul_self_lt_mul_self hnot]

end GoldbachScalar



namespace GoldbachScalar

private theorem log_step_two {x : ℝ} (hx : 0 < x) :
    1 / (x + 2) ≤ (Real.log (x + 2) - Real.log x) / 2 := by
  have hx' : 0 < x + 2 := by positivity
  have h := Real.one_sub_inv_le_log_of_pos (div_pos hx' hx)
  rw [Real.log_div hx'.ne' hx.ne', inv_div] at h
  have heq : 1 - x / (x + 2) = 2 * (1 / (x + 2)) := by
    field_simp
    ring
  linarith

/-- Including the final odd denominator gives the sharper induction invariant. -/
theorem odd_harmonic_through_le (k : ℕ) :
    (∑ j ∈ Finset.range (k + 1), 1 / (2 * (j : ℝ) + 1)) ≤
      1 + Real.log (2 * (k : ℝ) + 1) / 2 := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    rw [Finset.sum_range_succ]
    simp only [Nat.cast_succ]
    rw [show 2 * ((k : ℝ) + 1) + 1 = (2 * (k : ℝ) + 1) + 2 by ring]
    linarith [log_step_two (x := 2 * (k : ℝ) + 1) (by positivity)]

/-- The sum over `j < k`, including the empty range at `k = 0`. -/
theorem odd_harmonic_le (k : ℕ) :
    (∑ j ∈ Finset.range k, 1 / (2 * (j : ℝ) + 1)) ≤
      1 + Real.log (2 * (k : ℝ) + 1) / 2 := by
  have h := odd_harmonic_through_le k
  rw [Finset.sum_range_succ] at h
  linarith [show 0 ≤ 1 / (2 * (k : ℝ) + 1) by positivity]

-- The local step from GoldbachScalar.euler_step, kept private so this file
-- checks without building or importing a sibling .olean.
private theorem odd_euler_step {k : ℝ} (hk : 1 ≤ k) :
    (1 + 1 / (2*k*(2*k+1))) * (1 + 1 / (2*(k+1))) ≤ 1 + 1 / (2*k) := by
  have h : 0 < k := by linarith
  field_simp
  nlinarith

/-- The first `k` odd Euler factors (denominators `p*(p-1)`, `p = 3,5,…`). -/
theorem odd_euler_product_le (k : ℕ) :
    (∏ j ∈ Finset.range k,
      (1 + 1 / (2 * ((j : ℝ) + 1) * (2 * ((j : ℝ) + 1) + 1)))) ≤ 3 / 2 := by
  let f (j : ℕ) : ℝ := 1 + 1 / (2 * ((j : ℝ) + 1) * (2 * ((j : ℝ) + 1) + 1))
  have hp (n : ℕ) : 0 ≤ ∏ j ∈ Finset.range n, f j :=
    Finset.prod_nonneg fun j _ => by dsimp [f]; positivity
  have cap (n : ℕ) :
      (∏ j ∈ Finset.range n, f j) * (1 + 1 / (2 * ((n : ℝ) + 1))) ≤ 3 / 2 := by
    induction n with
    | zero => norm_num
    | succ n ih =>
      rw [Finset.prod_range_succ, Nat.cast_succ, mul_assoc]
      exact (mul_le_mul_of_nonneg_left (odd_euler_step (k := (n : ℝ) + 1) (by simp))
        (hp n)).trans ih
  change (∏ j ∈ Finset.range k, f j) ≤ 3 / 2
  calc
    _ = (∏ j ∈ Finset.range k, f j) * 1 := (mul_one _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (show 0 ≤ 1 / (2 * ((k : ℝ) + 1)) by positivity)) (hp k)
    _ ≤ _ := cap k

end GoldbachScalar

namespace GoldbachScalar

/-- For squarefree `d`, complementary divisors split `φ(d)` multiplicatively. -/
theorem sum_reciprocal_totient_divisors {d : ℕ} (hd : Squarefree d) :
    (∑ a ∈ d.divisors, (1 : ℝ) / (a.totient : ℝ)) = (d : ℝ) / (d.totient : ℝ) := by
  have hdφ : (d.totient : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.totient_eq_zero.not.mpr hd.ne_zero)
  apply (eq_div_iff hdφ).mpr
  rw [Finset.sum_mul]
  calc
    _ = ∑ a ∈ d.divisors, ((d / a).totient : ℝ) := by
      apply Finset.sum_congr rfl
      intro a ha
      have hmul : a * (d / a) = d := by
        rw [mul_comm, Nat.div_mul_cancel (Nat.dvd_of_mem_divisors ha)]
      have hcop := Nat.coprime_of_squarefree_mul (hmul.symm ▸ hd : Squarefree (a * (d / a)))
      have hφ : (d.totient : ℝ) = (a.totient : ℝ) * ((d / a).totient : ℝ) := by
        exact_mod_cast (congrArg Nat.totient hmul.symm).trans (Nat.totient_mul hcop)
      have haφ : (a.totient : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr
        (Nat.totient_pos.mpr (Nat.pos_of_mem_divisors ha)).ne'
      rw [hφ, ← mul_assoc, one_div, inv_mul_cancel₀ haφ, one_mul]
    _ = (d : ℝ) := by
      exact_mod_cast (Nat.sum_div_divisors d Nat.totient).trans (Nat.sum_totient d)

end GoldbachScalar

namespace GoldbachScalar

open Finset

/-- Sum up to the largest odd integer at most `D`, not the next odd integer. -/
theorem odd_harmonic_Icc_le {D : ℕ} (hD : 1 ≤ D) :
    (∑ b ∈ (Icc 1 D).filter Odd, (1 : ℝ) / b) ≤ 1 + Real.log D / 2 := by
  let k := (D - 1) / 2
  have htop : 2 * k + 1 ≤ D := by dsimp [k]; omega
  have hs : (Icc 1 D).filter Odd = (range (k + 1)).image (fun j => 2 * j + 1) := by
    ext b
    simp only [mem_filter, mem_Icc, mem_image, mem_range]
    constructor
    · rintro ⟨⟨_, hb⟩, j, rfl⟩
      exact ⟨j, by dsimp [k]; omega, rfl⟩
    · rintro ⟨j, hj, rfl⟩
      exact ⟨⟨by omega, by omega⟩, ⟨j, rfl⟩⟩
  rw [hs, sum_image (by intro i _ j _ h; dsimp at h; omega)]
  push_cast
  have hreal : 2 * (k : ℝ) + 1 ≤ D := by exact_mod_cast htop
  exact (odd_harmonic_through_le k).trans (by linarith [Real.log_le_log (by positivity) hreal])

/-- Expand a single squarefree summand over the ordered pairs with `a*b = d`. -/
private theorem reciprocal_totient_pairs {d : ℕ} (hd : Squarefree d) :
    (1 : ℝ) / d.totient = ∑ p ∈ d.divisorsAntidiagonal,
      (1 / ((p.1 : ℝ) * p.1.totient)) * (1 / (p.2 : ℝ)) := by
  rw [Nat.sum_divisorsAntidiagonal (fun a b : ℕ =>
    (1 / ((a : ℝ) * a.totient)) * (1 / (b : ℝ)))]
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne_zero
  calc
    _ = ((d : ℝ) / d.totient) / d := by field_simp
    _ = ∑ a ∈ d.divisors, ((1 : ℝ) / a.totient) / d := by
      rw [← sum_reciprocal_totient_divisors hd, sum_div]
    _ = _ := by
      apply sum_congr rfl
      intro a ha
      have heq : ((d / a : ℕ) : ℝ) * a = d := by
        exact_mod_cast Nat.div_mul_cancel (Nat.dvd_of_mem_divisors ha)
      simp [← heq, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc]

/-- Divisor-convolution bound for the H3 weight. Enlarging the factor pairs to
    a rectangle drops both the cutoff `a*b ≤ D` and the squarefreeness of `b`. -/
theorem odd_squarefree_reciprocal_totient_le {D : ℕ} (hD : 1 ≤ D) :
    (∑ d ∈ (Icc 1 D).filter (fun n => Odd n ∧ Squarefree n), (1 : ℝ) / d.totient) ≤
      (∑ a ∈ (Icc 1 D).filter (fun n => Odd n ∧ Squarefree n),
        1 / ((a : ℝ) * a.totient)) * (1 + Real.log D / 2) := by
  classical
  let S := (Icc 1 D).filter (fun n => Odd n ∧ Squarefree n)
  let B := (Icc 1 D).filter Odd
  let A (a : ℕ) : ℝ := 1 / ((a : ℝ) * a.totient)
  let w (p : ℕ × ℕ) : ℝ := A p.1 * (1 / (p.2 : ℝ))
  have hdj : Set.PairwiseDisjoint (↑S) Nat.divisorsAntidiagonal := by
    intro d _ e _ hne
    apply disjoint_left.mpr
    intro p hp hq
    exact hne ((Nat.mem_divisorsAntidiagonal.mp hp).1.symm.trans
      (Nat.mem_divisorsAntidiagonal.mp hq).1)
  have hsub : S.biUnion Nat.divisorsAntidiagonal ⊆ S ×ˢ B := by
    intro p hp
    obtain ⟨d, hd, hp⟩ := mem_biUnion.mp hp
    obtain ⟨hdD, hodd, hsq⟩ := mem_filter.mp hd
    have hle := (mem_Icc.mp hdD).2
    have ho := Nat.odd_mul.mp ((Nat.mem_divisorsAntidiagonal.mp hp).1.symm ▸ hodd : Odd (p.1 * p.2))
    have ha := Nat.fst_mem_divisors_of_mem_antidiagonal hp
    have hb := Nat.snd_mem_divisors_of_mem_antidiagonal hp
    have hI {x : ℕ} (hx : x ∈ d.divisors) : x ∈ Icc 1 D :=
      mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hx, (Nat.divisor_le hx).trans hle⟩
    exact mem_product.mpr ⟨mem_filter.mpr ⟨hI ha, ho.1,
      Squarefree.squarefree_of_dvd (Nat.dvd_of_mem_divisors ha) hsq⟩,
      mem_filter.mpr ⟨hI hb, ho.2⟩⟩
  change (∑ d ∈ S, (1 : ℝ) / d.totient) ≤ (∑ a ∈ S, A a) * _
  calc
    _ = ∑ d ∈ S, ∑ p ∈ d.divisorsAntidiagonal, w p := by
      exact sum_congr rfl fun d hd => reciprocal_totient_pairs (mem_filter.mp hd).2.2
    _ = ∑ p ∈ S.biUnion Nat.divisorsAntidiagonal, w p := (sum_biUnion hdj).symm
    _ ≤ ∑ p ∈ S ×ˢ B, w p := by
      apply sum_le_sum_of_subset_of_nonneg hsub
      intro p _ _; dsimp [w, A]; positivity
    _ = (∑ a ∈ S, A a) * (∑ b ∈ B, (1 : ℝ) / b) := by
      rw [sum_product, sum_mul]
      exact sum_congr rfl fun a _ => (mul_sum B (fun b : ℕ => (1 : ℝ) / b) (A a)).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left (odd_harmonic_Icc_le hD)
      (sum_nonneg fun a _ => by dsimp [A]; positivity)

end GoldbachScalar

namespace GoldbachScalar


private theorem prod_primeWeight {a : ℕ} (ha : Squarefree a) :
    (∏ p ∈ a.primeFactors, (1 / ((p : ℝ) * ((p - 1 : ℕ) : ℝ)))) = 1 / ((a : ℝ) * (a.totient : ℝ)) := by
  have hprod := Nat.prod_primeFactors_of_squarefree ha
  have hφ : a.totient = ∏ p ∈ a.primeFactors, (p - 1) := by
    rw [Nat.totient_eq_div_primeFactors_mul, hprod, Nat.div_self (Nat.pos_of_ne_zero ha.ne_zero),
      one_mul]
  have hp : (∏ p ∈ a.primeFactors, (p : ℝ)) = (a : ℝ) := by
    simpa only [Nat.cast_prod] using congrArg (fun n : ℕ => (n : ℝ)) hprod
  simp only [one_div, Finset.prod_inv_distrib, Finset.prod_mul_distrib,
    hp, ← Nat.cast_prod, ← hφ]

/-- The sum of `1 / (a * φ(a))` over odd squarefree `a ≤ D` is at most `3/2`. -/
theorem odd_euler_coefficient_le (D : ℕ) :
    (∑ a ∈ (Finset.Icc 1 D).filter (fun a => Odd a ∧ Squarefree a),
      (1 : ℝ) / ((a : ℝ) * (a.totient : ℝ))) ≤ 3 / 2 := by
  let A := (Finset.Icc 1 D).filter (fun a => Odd a ∧ Squarefree a)
  let oddAt (j : ℕ) := 2 * (j + 1) + 1
  let k := (D - 1) / 2
  let P := (Finset.range k).image oddAt
  have hsq {a : ℕ} (ha : a ∈ A) : Squarefree a := (Finset.mem_filter.mp ha).2.2
  have hinj : Set.InjOn Nat.primeFactors A := by
    intro a ha b hb hab
    calc
      a = ∏ p ∈ a.primeFactors, p := (Nat.prod_primeFactors_of_squarefree (hsq ha)).symm
      _ = ∏ p ∈ b.primeFactors, p := by rw [hab]
      _ = b := Nat.prod_primeFactors_of_squarefree (hsq hb)
  have hsub : A.image Nat.primeFactors ⊆ P.powerset := by
    intro t ht
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp ht
    apply Finset.mem_powerset.mpr
    intro p hp
    have haD := (Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1).2
    have hpa := Nat.le_of_mem_primeFactors hp
    have hp2 := (Nat.prime_of_mem_primeFactors hp).two_le
    obtain ⟨j, hj⟩ := (Finset.mem_filter.mp ha).2.1.of_dvd_nat (Nat.dvd_of_mem_primeFactors hp)
    apply Finset.mem_image.mpr
    exact ⟨j - 1, Finset.mem_range.mpr (by dsimp [k]; omega), by dsimp [oddAt]; omega⟩
  calc
    _ = ∑ t ∈ A.image Nat.primeFactors, ∏ p ∈ t, (1 / ((p : ℝ) * ((p - 1 : ℕ) : ℝ))) := by
      rw [Finset.sum_image hinj]
      exact Finset.sum_congr rfl fun a ha => (prod_primeWeight (hsq ha)).symm
    _ ≤ ∑ t ∈ P.powerset, ∏ p ∈ t, (1 / ((p : ℝ) * ((p - 1 : ℕ) : ℝ))) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg hsub
      exact fun t _ _ => Finset.prod_nonneg fun p _ => by positivity
    _ = ∏ p ∈ P, (1 + (1 / ((p : ℝ) * ((p - 1 : ℕ) : ℝ)))) := (Finset.prod_one_add P).symm
    _ = ∏ j ∈ Finset.range k,
        (1 + 1 / (2 * ((j : ℝ) + 1) * (2 * ((j : ℝ) + 1) + 1))) := by
      unfold P
      have hi : Function.Injective oddAt := by intro i j h; dsimp [oddAt] at h; omega
      rw [Finset.prod_image hi.injOn]
      apply Finset.prod_congr rfl
      intro j _
      have hpred : oddAt j - 1 = 2 * (j + 1) := by simp [oddAt]
      simp only [hpred, oddAt, Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat]
      rw [mul_comm (2 * ((j : ℝ) + 1) + 1)]
    _ ≤ 3 / 2 := odd_euler_product_le k

end GoldbachScalar

open Finset
namespace GoldbachScalar

theorem log_weight_le_unfiltered {n D : ℕ} (hn : Even n) (hD : 1 ≤ D) :
    (∑ d ∈ (Icc 2 D).filter (fun d => d.Coprime n),
       |(ArithmeticFunction.moebius d : ℝ)| * Real.log d / d.totient) ≤
     Real.log D * ∑ d ∈ (Icc 1 D).filter (fun d => Odd d ∧ Squarefree d), (1:ℝ)/d.totient := by
  classical
  let S := (Icc 2 D).filter (fun d => d.Coprime n)
  let T := (Icc 1 D).filter (fun d => Odd d ∧ Squarefree d)
  let f := fun d : ℕ => |(ArithmeticFunction.moebius d : ℝ)| * Real.log d / d.totient
  change ∑ d ∈ S, f d ≤ Real.log D * ∑ d ∈ T, (1:ℝ)/d.totient
  have hs : S.filter Squarefree ⊆ T := by
    intro d hd
    obtain ⟨hsd,hq⟩ := mem_filter.mp hd
    obtain ⟨hr,hc⟩ := mem_filter.mp hsd
    obtain ⟨h2,hupper⟩ := mem_Icc.mp hr
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,hupper⟩, (hc.of_dvd_right hn.two_dvd).odd_of_right, hq⟩
  rw [Finset.mul_sum]
  calc ∑ d ∈ S, f d = ∑ d ∈ S.filter Squarefree, f d := by
         symm
         apply sum_subset (filter_subset _ _)
         intro d hd hbad
         have hnq : ¬ Squarefree d := fun h => hbad (mem_filter.mpr ⟨hd,h⟩)
         simp [f,ArithmeticFunction.moebius_eq_zero_of_not_squarefree hnq]
       _ ≤ ∑ d ∈ S.filter Squarefree, Real.log D * ((1:ℝ)/d.totient) := by
         apply sum_le_sum
         intro d hd
         obtain ⟨hsd,hq⟩ := mem_filter.mp hd
         obtain ⟨hlo,hhi⟩ := mem_Icc.mp (mem_filter.mp hsd).1
         have ha : |(ArithmeticFunction.moebius d : ℝ)| = 1 := by
           exact_mod_cast ArithmeticFunction.abs_moebius_eq_one_of_squarefree hq
         have hlog : Real.log (d:ℝ) ≤ Real.log D := Real.log_le_log (by exact_mod_cast (show 0 < d by omega)) (by exact_mod_cast hhi)
         simpa [f,ha,div_eq_mul_inv] using mul_le_mul_of_nonneg_right hlog (show 0 ≤ ((d.totient : ℝ)⁻¹) by positivity)
       _ ≤ ∑ d ∈ T, Real.log D * ((1:ℝ)/d.totient) := by
         apply sum_le_sum_of_subset_of_nonneg hs
         intro d _ _
         exact mul_nonneg (Real.log_nonneg (by exact_mod_cast hD)) (by positivity)

end GoldbachScalar
open Finset
namespace GoldbachScalar

theorem goldbach_large_weight {n : ℕ} (hn : 3594641 ≤ n) (he : Even n) :
  let D := Nat.sqrt (n / Nat.sqrt (Nat.sqrt n))
  (∑ d ∈ (Icc 2 D).filter (fun d => d.Coprime n),
       |(ArithmeticFunction.moebius d : ℝ)| * Real.log d / d.totient) ≤
      (9/50 : ℝ) * (Real.log n)^2 := by
  let D := Nat.sqrt (n / Nat.sqrt (Nat.sqrt n))
  have np : 0 < n := by omega
  have hD : 1 ≤ D := by
    change 0 < Nat.sqrt _
    exact Nat.sqrt_pos.mpr (Nat.div_pos ((Nat.sqrt_le_self _).trans (Nat.sqrt_le_self _))
      (Nat.sqrt_pos.mpr (Nat.sqrt_pos.mpr np)))
  have hz := Real.log_nonneg (show 1 ≤ (D:ℝ) by exact_mod_cast hD)
  have hr : (D:ℝ)^5 ≤ (n:ℝ)^2 := by exact_mod_cast cutoff_pow hn
  have hpD : (0 : ℝ) < D := by exact_mod_cast hD
  have hcut := Real.log_le_log (pow_pos hpD 5) hr
  rw [Real.log_pow, Real.log_pow] at hcut
  have hexp : Real.exp 10 ≤ (n:ℝ) := calc
    Real.exp 10 = (Real.exp 1)^10 := by rw [← Real.exp_nat_mul]; norm_num
    _ ≤ (3 : ℝ)^10 := pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_three.le _
    _ ≤ (n:ℝ) := by exact_mod_cast (show 3^10 ≤ n by omega)
  have hL : (10:ℝ) ≤ Real.log n := (Real.le_log_iff_exp_le (by exact_mod_cast np)).mpr hexp
  have hmul := mul_le_mul_of_nonneg_right (odd_euler_coefficient_le D)
      (show 0 ≤ 1 + Real.log D / 2 by linarith)
  have hsum := (odd_squarefree_reciprocal_totient_le hD).trans hmul
  have hW := (log_weight_le_unfiltered he hD).trans (mul_le_mul_of_nonneg_left hsum hz)
  refine hW.trans ?_
  have hcut' : Real.log D ≤ 2 * Real.log n / 5 := by push_cast at hcut; linarith
  have hmono := mul_nonneg (sub_nonneg.mpr hcut') (show 0 ≤ 2*Real.log n/5 + Real.log D by linarith)
  nlinarith [mul_nonneg (sub_nonneg.mpr hL) (show 0 ≤ Real.log n by linarith)]

end GoldbachScalar


open Finset
namespace OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H2_R1_H2_R1

/-- Finite certificate with a stronger constant than the target, n/32. -/
def H1 : Prop := ∀ n : ℕ, 50000 < n → n ≤ 3594640 → Even n →
  let D := Nat.sqrt (n / Nat.sqrt (Nat.sqrt n))
  let θ : ℝ := ∑ p ∈ (Icc 1 n).filter Nat.Prime, Real.log (p : ℝ)
  |θ - (n : ℝ)| * (∑ d ∈ (Icc 2 D).filter (fun d => d.Coprime n),
    |(ArithmeticFunction.moebius d : ℝ)| * Real.log (d : ℝ) / (Nat.totient d : ℝ)) ≤ (n : ℝ) / 32

/-- Integer specialization of the explicit Chebyshev bound. -/
def H2 : Prop := ∀ n : ℕ, 3594641 ≤ n →
  |(∑ p ∈ (Icc 1 n).filter Nat.Prime, Real.log (p : ℝ)) - (n : ℝ)| ≤
    (n : ℝ) / (5 * (Real.log (n : ℝ))^2)

theorem main : H1 → H2 → OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H2_R1.H2 := by
  intro low theta n hn heven
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  by_cases hs : n ≤ 3594640
  · exact (low n hn hs heven).trans (by linarith : (n : ℝ)/32 ≤ n/24)
  · have hb : 3594641 ≤ n := by omega
    have hl : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
    have hc : 0 ≤ (9/50 : ℝ) * (Real.log (n : ℝ))^2 := by positivity
    refine le_trans (mul_le_mul_of_nonneg_left (GoldbachScalar.goldbach_large_weight hb heven) (abs_nonneg _)) ?_
    refine le_trans (mul_le_mul_of_nonneg_right (theta n hb) hc) ?_
    calc (n : ℝ) / (5 * (Real.log (n : ℝ))^2) * ((9/50 : ℝ) * (Real.log (n : ℝ))^2)
        = 9 * n / 250 := by
            field_simp [ne_of_gt hl]
            norm_num
      _ ≤ n / 24 := by linarith

end OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H2_R1_H2_R1


