import SunWeightedEH.Exchange
import SunWeightedEH.Core
import SunWeightedEH.Coefficient
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Tactic.Ring

/-! # The zero-weight specialization in the support criterion

Section 3 of `Sun_weighted_Erdos_Heilbronn_proof.md`. First factor out the homogeneous
within-colour Vandermondes and the nonzero scalar factors. Only then set the variables
at the nonzero weights to zero. -/
namespace SunWeightedEH.SupportBridge
open Finset MvPolynomial
open scoped BigOperators
noncomputable section
variable {F : Type*} [Field F] {h t k : ℕ}

/-- Strictly ordered position pairs. -/
def pairs (h : ℕ) : Finset (Fin h × Fin h) := univ.filter fun p => p.1 < p.2

def equalCount (w : Fin h → F) : ℕ := by classical exact ((pairs h).filter fun p => w p.2 = w p.1).card

def diffCount (w : Fin h → F) : ℕ := by classical exact ((pairs h).filter fun p => w p.2 ≠ w p.1).card

omit [Field F] in
theorem count_sum (w : Fin h → F) : equalCount w + diffCount w = ∑ i : Fin h, i.val := by
  classical
  rw [equalCount, diffCount, card_filter_add_card_filter_not]
  calc
    _ = ∑ _p ∈ pairs h, 1 := by simp
    _ = _ := by rw [sum_finset_product_right (pairs h) univ (fun j => Iio j) (by simp [pairs])]; simp [Fin.card_Iio]

private def dx (p : Fin h × Fin h) : MvPolynomial (Fin h) F := X p.2 - X p.1
private def dw (w : Fin h → F) (p : Fin h × Fin h) : F := w p.2 - w p.1

/-- The product of the within-colour Vandermondes times the nonzero scalar from
all unequal pairs. The complementary factor has constant term one. -/
def homogeneousFactor (w : Fin h → F) : MvPolynomial (Fin h) F := by
  classical exact ∏ p ∈ pairs h, if w p.2 = w p.1 then dx p else C (dw w p)

private def normFactor (w : Fin h → F) (p : Fin h × Fin h) : MvPolynomial (Fin h) F := by
  classical exact if w p.2 = w p.1 then 1 else 1 + dx p * C (dw w p)⁻¹

/-- The normalized product over unequal pairs; no polynomial division is used. -/
def quotient (w : Fin h → F) : MvPolynomial (Fin h) F := ∏ p ∈ pairs h, normFactor w p

theorem det_factor (w : Fin h → F) :
    (Matrix.vandermonde (fun i => (X i : MvPolynomial (Fin h) F) + C (w i))).det =
      homogeneousFactor w * quotient w := by
  classical
  rw [Matrix.det_vandermonde, homogeneousFactor, quotient, ← prod_mul_distrib,
    prod_finset_product (pairs h) univ (fun i => Ioi i) (by simp [pairs])]
  apply prod_congr rfl; intro i _; apply prod_congr rfl; intro j _
  by_cases he : w j = w i
  · simp [normFactor, dx, he]
  · have hn : w j - w i ≠ 0 := sub_ne_zero.mpr he
    simp only [normFactor, dx, dw, he, if_false]
    rw [mul_add, mul_one, mul_left_comm, ← map_mul, mul_inv_cancel₀ hn, map_one, mul_one, map_sub]
    ring

theorem homogeneousFactor_hom (w : Fin h → F) : (homogeneousFactor w).IsHomogeneous (equalCount w) := by
  classical
  unfold homogeneousFactor equalCount
  rw [card_filter]
  apply IsHomogeneous.prod
  intro p _
  by_cases he : w p.2 = w p.1
  · simp only [he, if_true]; exact (isHomogeneous_X F _).sub (isHomogeneous_X F _)
  · simp only [he, if_false]; exact isHomogeneous_C _ _

theorem homogeneousFactor_ne_zero (w : Fin h → F) : homogeneousFactor w ≠ 0 := by
  classical
  apply prod_ne_zero_iff.mpr; intro p hp
  have hlt : p.1 < p.2 := (mem_filter.mp hp).2
  by_cases he : w p.2 = w p.1
  · simpa [he, dx] using (sub_ne_zero.mpr (MvPolynomial.X_injective (R := F) |>.ne hlt.ne'))
  · simp only [if_neg he]; exact MvPolynomial.C_ne_zero.mpr (sub_ne_zero.mpr he)

/-- Zero weights occupy the first block. The second block is indexed by positions,
not by distinct labels. -/
def padded (t : ℕ) (w : Fin k → F) : Fin (t+k) → F := Fin.append (fun _ : Fin t => 0) w

def reciprocals (w : Fin k → F) : Multiset F := univ.val.map (fun j => -(w j)⁻¹)

def specialize (F : Type*) [Field F] (t k : ℕ) :
    MvPolynomial (Fin (t+k)) F →ₐ[F] MvPolynomial (Fin t) F :=
  killCompl (Fin.castAdd_injective t k)

private lemma spec_left (i : Fin t) : specialize F t k (X (i.castAdd k)) = X i := by
  rw [← rename_X (R := F) (Fin.castAdd k), specialize, killCompl_rename_app]

private lemma spec_right (j : Fin k) : specialize F t k (X (j.natAdd t)) = 0 := by
  have h : j.natAdd t ∉ Set.range (Fin.castAdd k : Fin t → Fin (t+k)) := by
    rintro ⟨i,he⟩
    have := congrArg Fin.val he
    simp only [Fin.val_castAdd, Fin.val_natAdd] at this
    omega
  simp only [specialize, killCompl, aeval_X, dif_neg h]

private lemma spec_const (x : F) : specialize F t k (C x) = C x := killCompl_C _ x

private lemma prod_norm (w : Fin h → F) : quotient w =
    ∏ i : Fin h, ∏ j : Fin h, if i < j then normFactor w (i,j) else 1 := by
  classical
  rw [quotient, pairs, Finset.prod_filter, ← Finset.prod_product', Finset.univ_product_univ]

private lemma independent_product_eq (w : Fin k → F) :
    Exchange.independentProduct (Exchange.poly (reciprocals w)) t =
    ∏ i : Fin t, ∏ j : Fin k, (1 + X i * C (-(w j)⁻¹)) := by
  classical
  have he : Exchange.poly (reciprocals w) = ∏ j : Fin k, (1 + Polynomial.X * Polynomial.C (-(w j)⁻¹)) := by
    unfold Exchange.poly reciprocals
    simp [Finset.prod, Function.comp_def]
  unfold Exchange.independentProduct
  rw [he]
  apply prod_congr rfl; intro i _
  simp [Polynomial.eval₂_finsetProd]
  apply prod_congr rfl; intro j _; ring

theorem specialize_quotient (w : Fin k → F) (hw : ∀ j, w j ≠ 0) :
    specialize F t k (quotient (padded t w)) =
      Exchange.independentProduct (Exchange.poly (reciprocals w)) t := by
  classical
  rw [prod_norm, independent_product_eq, map_prod, Fin.prod_univ_add]
  simp_rw [map_prod, Fin.prod_univ_add (a := t) (b := k)]
  have hlr (i : Fin t) (j : Fin k) : i.castAdd k < j.natAdd t := by
    change i.val < t+j.val; omega
  have hrl (j : Fin k) (i : Fin t) : ¬j.natAdd t < i.castAdd k := (hlr i j).not_gt
  simp [apply_ite, normFactor, padded, Fin.append_left, Fin.append_right, hlr, hrl, hw, dx, dw,
    spec_left, spec_right, mul_neg, neg_mul]

/-- The literal product remaining after removing *only* the within-colour differences. -/
def rawQuotient (w : Fin h → F) : MvPolynomial (Fin h) F := by
  classical exact ∏ p ∈ (pairs h).filter (fun p => w p.2 ≠ w p.1), (dx p + C (dw w p))

def colourFactor (w : Fin h → F) : MvPolynomial (Fin h) F := by
  classical exact ∏ p ∈ (pairs h).filter (fun p => w p.2 = w p.1), dx p

def crossConstant (w : Fin h → F) : F := by
  classical exact ∏ p ∈ (pairs h).filter (fun p => w p.2 ≠ w p.1), dw w p

theorem crossConstant_ne_zero (w : Fin h → F) : crossConstant w ≠ 0 := by
  classical exact prod_ne_zero_iff.mpr fun _ hp => sub_ne_zero.mpr (mem_filter.mp hp).2

theorem rawQuotient_eq (w : Fin h → F) : rawQuotient w = C (crossConstant w) * quotient w := by
  classical
  simp only [rawQuotient, crossConstant, quotient, prod_filter, map_prod, ← prod_mul_distrib]
  apply prod_congr rfl; intro p _
  by_cases he : w p.2 = w p.1
  · simp [he, normFactor]
  · simp only [if_pos he, normFactor, if_neg he]
    have hn : dw w p ≠ 0 := sub_ne_zero.mpr he
    rw [mul_add, mul_one, mul_left_comm, ← map_mul, mul_inv_cancel₀ hn, map_one, mul_one, add_comm]

theorem det_colour_mul_raw (w : Fin h → F) :
    (Matrix.vandermonde (fun i => (X i : MvPolynomial (Fin h) F) + C (w i))).det =
      colourFactor w * rawQuotient w := by
  classical
  rw [det_factor, rawQuotient_eq, ← mul_assoc]; congr 1
  simp only [homogeneousFactor, colourFactor, crossConstant, prod_filter, map_prod, ← prod_mul_distrib]
  apply prod_congr rfl; intro p _
  by_cases he : w p.2 = w p.1 <;> simp [he]

/-- No normalization assumed: after removing the within-colour factor, specializing
at zero away from the zero-weight slots gives a nonzero constant times the product. -/
theorem specialize_rawQuotient (t : ℕ) (w : Fin k → F) (hw : ∀ j, w j ≠ 0) :
    specialize F t k (rawQuotient (padded t w)) = C (crossConstant (padded t w)) *
      Exchange.independentProduct (Exchange.poly (reciprocals w)) t := by
  rw [rawQuotient_eq, map_mul, spec_const, specialize_quotient w hw]

/-- A homogeneous factor shifts *all* homogeneous components, not just the lowest. -/
theorem component_mul_of_homogeneous {σ : Type*} (H Q : MvPolynomial σ F) (e r : ℕ)
    (hH : H.IsHomogeneous e) :
    homogeneousComponent (e+r) (H*Q) = H * homogeneousComponent r Q := by
  classical
  induction Q using MvPolynomial.induction_on' with
  | monomial a c =>
    have hM : (monomial a c).IsHomogeneous a.degree := isHomogeneous_monomial _ rfl
    rw [homogeneousComponent_of_mem (hH.mul hM), homogeneousComponent_of_mem hM]
    by_cases he : r = a.degree <;> simp [he]
  | add p q hp hq => rw [mul_add, map_add, hp, hq, map_add, mul_add]

/-- Section 3's support-to-Vandermonde implication, for arbitrary reachable deficit r.
The statement is independent of characteristic and input-set size. -/
theorem component_ne_zero_of_reachable (t : ℕ) (w : Fin k → F) (hw : ∀ j, w j ≠ 0) (r : ℕ)
    (hr : Exchange.Reachable (Exchange.poly (reciprocals w)) t r) :
    homogeneousComponent (equalCount (padded t w) + r)
      (Matrix.vandermonde (fun i => (X i : MvPolynomial (Fin (t+k)) F) + C (padded t w i))).det ≠ 0 := by
  classical
  obtain ⟨a,ha,hc⟩ := hr.exists_coefficient
  have hab : (a.mapDomain (Fin.castAdd k)).degree = r := by
    rw [Finsupp.degree_mapDomain, Finsupp.degree_eq_sum, ha]
  rw [← specialize_quotient w hw, specialize, coeff_killCompl] at hc
  have hQ : homogeneousComponent r (quotient (padded t w)) ≠ 0 := by
    intro hz
    have hh := congrArg (coeff (a.mapDomain (Fin.castAdd k))) hz
    rw [coeff_homogeneousComponent, if_pos hab, coeff_zero] at hh
    exact hc hh
  rw [det_factor, component_mul_of_homogeneous _ _ _ _ (homogeneousFactor_hom _)]
  exact mul_ne_zero (homogeneousFactor_ne_zero _) hQ

/-- Interface for `Coefficient.card_permOutputs_of_component`: the component has
exactly the degree required for gain d when the support witness fills D-d. -/
theorem component_for_gain (t : ℕ) (w : Fin k → F) (hw : ∀ j, w j ≠ 0) (d : ℕ)
    (hd : d ≤ diffCount (padded t w))
    (hr : Exchange.Reachable (Exchange.poly (reciprocals w)) t (diffCount (padded t w) - d)) :
    homogeneousComponent ((∑ i : Fin (t+k), i.val) - d)
      (Matrix.vandermonde (fun i => (X i : MvPolynomial (Fin (t+k)) F) + C (padded t w i))).det ≠ 0 := by
  have hs := count_sum (padded t w)
  have hh : (∑ i : Fin (t+k), i.val) - d = equalCount (padded t w) + (diffCount (padded t w) - d) := by omega
  rw [hh]
  exact component_ne_zero_of_reachable t w hw _ hr

/-- The bag of all labelled slots; in contrast to `Finset.image`, this keeps repeats. -/
def bag {α : Type*} (w : Fin h → α) : Multiset α := univ.val.map w

private lemma diffCount_sum {α : Type*} (w : Fin h → α) [DecidableEq α] : diffCount w =
    ∑ i : Fin h, ∑ j : Fin h, if i < j then (if w j = w i then 0 else 1) else 0 := by
  classical
  rw [diffCount, Finset.card_filter, pairs, Finset.sum_filter, ← Finset.sum_product', Finset.univ_product_univ]
  apply sum_congr rfl; intro p _
  by_cases he : w p.2 = w p.1 <;> simp [he]

/-- Identification of the ordered-index count used in the determinant with the
unordered positional multiset count used to select and exchange slots. -/
theorem diffCount_eq_bag {α : Type*} [DecidableEq α] (w : Fin h → α) :
    diffCount w = Exchange.unequalPairs (bag w) := by
  classical
  induction h with
  | zero => simp [diffCount, pairs, bag, Exchange.unequalPairs, Multiset.powersetCard_zero_right]
  | succ n ih =>
    let v : Fin n → α := fun i => w i.succ
    have hb : bag w = w 0 ::ₘ bag v := by simp [bag, List.ofFn_succ, v]
    have hh (u : α) : ((univ : Finset (Fin n)).filter fun j => u = v j).card = (bag v).count u := by
      rw [bag, Multiset.count_map]; rfl
    have hn (u : α) : (∑ j, if v j = u then 0 else 1) = (bag v).card - (bag v).count u := by
      have hc := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin n))) (fun j => u = v j)
      rw [hh] at hc
      have hd : (∑ j, if v j = u then 0 else 1) = ((univ : Finset (Fin n)).filter fun j => ¬u = v j).card := by
        rw [Finset.card_filter]; apply sum_congr rfl; intro j _; by_cases he : v j = u <;> simp_all [eq_comm]
      rw [hd]; have hm : (bag v).card = (univ : Finset (Fin n)).card := Multiset.card_map ..
      omega
    rw [hb, Exchange.unequalPairs_cons, ← ih v, diffCount_sum w, diffCount_sum v, Fin.sum_univ_succ]
    simp_rw [Fin.sum_univ_succ (n := n)]
    simpa [v, add_comm] using hn (w 0)

private lemma padded_bag (t : ℕ) (w : Fin k → F) : bag (padded t w) = Multiset.replicate t 0 + bag w := by
  simp only [bag, padded, Fin.univ_val_map, List.ofFn_fin_append, List.ofFn_const]
  rfl

/-- Map the reciprocal bag back to the original bag. This works without the
nonzero assumption since negative inversion is an involution on the whole field. -/
theorem bag_of_reciprocals (w : Fin k → F) :
    (reciprocals w).map (fun u => -(u⁻¹)) = bag w := by
  unfold reciprocals bag
  rw [Multiset.map_map]
  simp only [Function.comp_def, inv_neg, inv_inv, neg_neg]

/-- The gain count in §§4–5 and the determinant count agree without assuming
that distinct slots have distinct weights. -/
theorem diffCount_padded [DecidableEq F] (t : ℕ) (w : Fin k → F) (hw : ∀ i, w i ≠ 0) :
    diffCount (padded t w) = Core.paddedPairs t (reciprocals w) := by
  have hz : 0 ∉ bag w := by simp [bag, List.mem_ofFn, hw]
  have he : reciprocals w = (bag w).map (fun x => -(x⁻¹)) := by
    unfold reciprocals bag; rw [Multiset.map_map]; rfl
  rw [diffCount_eq_bag, padded_bag, ← Exchange.corePairs_reciprocals t (bag w) hz, ← he]
  simp [Exchange.corePairs, Core.paddedPairs, Core.unlikePairs_eq_powersetCard, Exchange.unequalPairs]

/-- Support to permutation sumset cardinality on every injectively labelled input set. -/
theorem permOutputs_of_reachable [DecidableEq F] (t : ℕ) (w : Fin k → F) (hw : ∀ i, w i ≠ 0)
    (y : Fin (t+k) → F) (hy : Function.Injective y) (d : ℕ)
    (hd : d ≤ Core.paddedPairs t (reciprocals w))
    (hchar : ringChar F = 0 ∨ (d < ringChar F ∧ t+k ≤ ringChar F))
    (hr : Exchange.Reachable (Core.slotPoly (reciprocals w)) t (Core.paddedPairs t (reciprocals w) - d)) :
    d+1 ≤ (Coefficient.permOutputs (padded t w) y).card := by
  rw [← diffCount_padded t w hw] at hd hr
  have hs := count_sum (padded t w)
  apply Coefficient.card_permOutputs_of_component _ _ hy _ _ _ hchar (component_for_gain t w hw d hd hr)
  unfold Coefficient.stair; omega

/-- A multiset chosen in §§4–5 is a bag of negative reciprocals. Reconstruct
labelled original weights by the same involution, preserving all multiplicities. -/
theorem index_reciprocals (s : Multiset F) (hs : ∀ u ∈ s, u ≠ 0) :
    ∃ w : Fin s.card → F, (∀ i, w i ≠ 0) ∧ reciprocals w = s := by
  rw [← s.length_toList]
  refine ⟨fun i => -(s.toList.get i)⁻¹, ?_, ?_⟩
  · intro i
    exact neg_ne_zero.mpr (inv_ne_zero (hs _ (Multiset.mem_toList.mp (List.get_mem ..))))
  · simp only [reciprocals, Fin.univ_val_map, inv_neg, inv_inv, neg_neg, List.ofFn_get, Multiset.coe_toList]

/-- Multiset-in, indexed-core-out interface: for the one enumeration determined
by the chosen slots, the gain holds on *every* injectively labelled input tuple. -/
theorem permOutputs_of_core [DecidableEq F] (s : Multiset F) (hs : ∀ u ∈ s, u ≠ 0) (t d : ℕ)
    (hd : d ≤ Core.paddedPairs t s) (hr : Exchange.Reachable (Core.slotPoly s) t (Core.paddedPairs t s - d))
    (hchar : ringChar F = 0 ∨ (d < ringChar F ∧ t+s.card ≤ ringChar F)) :
    ∃ w : Fin s.card → F, (∀ i, w i ≠ 0) ∧ reciprocals w = s ∧
      ∀ y : Fin (t+s.card) → F, Function.Injective y → d+1 ≤ (Coefficient.permOutputs (padded t w) y).card := by
  obtain ⟨w,hw,he⟩ := index_reciprocals s hs
  refine ⟨w, hw, he, fun y hy => permOutputs_of_reachable t w hw y hy d ?_ hchar ?_⟩
  · rwa [he]
  · rwa [he]

#print axioms permOutputs_of_core
#print axioms diffCount_padded
#print axioms permOutputs_of_reachable
#print axioms specialize_rawQuotient
#print axioms specialize_quotient
#print axioms component_ne_zero_of_reachable
#print axioms component_for_gain
end
end SunWeightedEH.SupportBridge
