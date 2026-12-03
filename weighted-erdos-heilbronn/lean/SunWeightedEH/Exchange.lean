import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.CharP.Basic
import Mathlib.Data.Multiset.Powerset
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! # Exchanging a spare reciprocal

Section 5 of the private candidate manuscript `Sun_weighted_Erdos_Heilbronn_proof.md`,
for Conjecture 1.1 of Sun and Zhao, *Linear extension of the Erdős–Heilbronn conjecture*.
The slots are a multiset: equal values do not identify positions.
-/
namespace SunWeightedEH.Exchange
open Polynomial Multiset
open scoped Polynomial
variable {F : Type*} [Field F]

/-- The independent-slot support test uses the genuine product of linear factors. -/
noncomputable def poly (s : Multiset F) : F[X] :=
  (s.map fun u => 1 + X * C u).prod

@[simp] theorem poly_empty : poly (0 : Multiset F) = 1 := by simp [poly]

theorem poly_cons (u : F) (s : Multiset F) :
    poly (u ::ₘ s) = poly s + (poly s * C u) * X := by
  simp only [poly, map_cons, prod_cons, add_mul, one_mul]
  ring

theorem coeff_cons_succ (u : F) (s : Multiset F) (j : ℕ) :
    (poly (u ::ₘ s)).coeff (j+1) = (poly s).coeff (j+1) + (poly s).coeff j * u := by
  rw [poly_cons, coeff_add, coeff_mul_X, coeff_mul_C]

@[simp] theorem coeff_zero_poly (s : Multiset F) : (poly s).coeff 0 = 1 := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons u s ih => simp [poly_cons, ih]

/-- The two-root Newton identity applies even when the two indicated roots coincide. -/
theorem two_values_identity (s : Multiset F) (a v : F) (h : ∀ u ∈ s, u = a ∨ u = v) :
    2 * (poly s).coeff 2 = ((poly s).coeff 1)^2 - (a+v)*(poly s).coeff 1 + s.card * a * v := by
  induction s using Multiset.induction_on with
  | empty => simp [Polynomial.coeff_one]
  | cons u s ih =>
    have ih' := ih (fun w hw => h w (mem_cons_of_mem hw))
    have hu := h u (mem_cons_self _ _)
    simp only [show 2 = 1+1 by rfl, coeff_cons_succ, coeff_zero_poly, one_mul, card_cons,
      Nat.cast_add, Nat.cast_one]
    rcases hu with rfl | rfl <;> linear_combination ih'

/-- A spare v can be exchanged for a slot avoiding both v and the original linear coefficient.
Only the vanishing *quadratic* coefficient is needed for this selection. -/
theorem exists_exchange_slot (s : Multiset F) (v : F) (hv : v ≠ 0)
    (ha : (poly s).coeff 1 ≠ 0) (hk : (s.card : F) ≠ 1) (h₂ : (poly s).coeff 2 = 0) :
    ∃ u ∈ s, u ≠ v ∧ u ≠ (poly s).coeff 1 := by
  classical
  by_contra! hn
  have h := two_values_identity s ((poly s).coeff 1) v (by
    intro u hu
    by_cases huv : u = v
    · exact Or.inr huv
    · exact Or.inl (hn u hu huv))
  have hz : ((s.card : F) - 1) * (poly s).coeff 1 * v = 0 := by
    rw [h₂] at h
    linear_combination -h
  exact (mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr hk) ha) hv) hz

/-- Exact new coefficients, with no condition on the new linear coefficient. -/
theorem exchange_coefficients (g : Multiset F) (u v : F)
    (h₂ : (poly (u ::ₘ g)).coeff 2 = 0) (h₃ : (poly (u ::ₘ g)).coeff 3 = 0) :
    (poly (v ::ₘ g)).coeff 2 = (v-u)*((poly (u ::ₘ g)).coeff 1-u) ∧
    (poly (v ::ₘ g)).coeff 3 = -u*(v-u)*((poly (u ::ₘ g)).coeff 1-u) := by
  simp only [show 3 = 2+1 by rfl, show 2 = 1+1 by rfl, coeff_cons_succ, coeff_zero_poly,
    one_mul] at h₂ h₃ ⊢
  constructor
  · linear_combination h₂
  · linear_combination h₃ + (v-u)*h₂

/-- The number of unordered *position pairs* with different labels. For a fixed
size-two submultiset this tests nodup; `powersetCard` preserves multiplicities. -/
def unequalPairs {α : Type*} [DecidableEq α] (s : Multiset α) : ℕ :=
  (s.powersetCard 2).countP Multiset.Nodup

/-- Adding a slot forms one new unequal pair for each different old label. -/
theorem unequalPairs_cons {α : Type*} [DecidableEq α] (u : α) (s : Multiset α) :
    unequalPairs (u ::ₘ s) = unequalPairs s + (s.card - s.count u) := by
  unfold unequalPairs
  rw [powersetCard_cons, countP_add, powersetCard_one, countP_map, ← countP_eq_card_filter,
    countP_map, ← countP_eq_card_filter]
  have hs := Multiset.card_eq_countP_add_countP (fun x => x = u) s
  have he : (s.countP fun x => (u ::ₘ {x}).Nodup) = s.countP (fun x => ¬x = u) := by
    apply Multiset.countP_congr rfl
    intro x _
    simp [eq_comm]
  change _ + (s.countP fun x => (u ::ₘ {x}).Nodup) = _
  rw [he]
  have hcount : (s.countP fun x => x = u) = s.count u := by
    simp [Multiset.count, eq_comm]
  congr 1
  omega

/-- Count the unequal pairs of the padded core (t zero slots, with selected
nonzero labels recorded by their reciprocals). -/
def corePairs {α : Type*} [DecidableEq α] (t : ℕ) (s : Multiset α) : ℕ := t * s.card + unequalPairs s

/-- Relabelling slots injectively (in particular by negative reciprocal) preserves
all unequal pairs with their positional multiplicities. -/
theorem unequalPairs_map {α β : Type*} [DecidableEq α] [DecidableEq β]
    (g : α → β) (hg : Function.Injective g) (s : Multiset α) :
    unequalPairs (s.map g) = unequalPairs s := by
  induction s using Multiset.induction_on with
  | empty => rfl
  | cons u s ih =>
    rw [map_cons, unequalPairs_cons, unequalPairs_cons, ih, card_map, count_map_eq_count' g s hg]

/-- The core count is exactly the ordinary unequal-pair count after padding by real
zero slots. The equation assumes that none of the selected slots is already zero. -/
theorem unequalPairs_padded [DecidableEq F] (t : ℕ) (s : Multiset F) (hs : 0 ∉ s) :
    unequalPairs (replicate t 0 + s) = corePairs t s := by
  have hz := Multiset.count_eq_zero_of_notMem hs
  unfold corePairs
  induction t with
  | zero => simp
  | succ t ih =>
    rw [replicate_succ, cons_add, unequalPairs_cons, ih, card_add, card_replicate, count_add,
      count_replicate_self, hz, Nat.succ_mul]
    omega

/-- The number D computed on reciprocals really counts unequal original weight pairs,
including the comparisons with zero padding. -/
theorem corePairs_reciprocals [DecidableEq F] (t : ℕ) (s : Multiset F) (hs : 0 ∉ s) :
    corePairs t (s.map fun w => -(w⁻¹)) = unequalPairs (replicate t 0 + s) := by
  rw [unequalPairs_padded t s hs]
  simp only [corePairs, card_map, unequalPairs_map (fun w : F => -(w⁻¹))
    (neg_injective.comp inv_injective)]

/-- Swapping u for v leaves the zero/nonzero comparisons unchanged; this is the
exact, subtraction-free form of the correction to the internal pair count. -/
theorem corePairs_exchange {α : Type*} [DecidableEq α] (t : ℕ) (s : Multiset α) (u v : α) :
    corePairs t (v ::ₘ s) + s.count v = corePairs t (u ::ₘ s) + s.count u := by
  have hu := Multiset.count_le_card u s
  have hv := Multiset.count_le_card v s
  simp only [corePairs, card_cons, unequalPairs_cons]
  omega

/-- A witness consists of exactly t exponents, one in the support for each
independent copy of the polynomial. This is not a coefficient of f(X)^t. -/
def Reachable (f : F[X]) (t r : ℕ) : Prop :=
  ∃ es : Multiset ℕ, es.card = t ∧ es.sum = r ∧ ∀ e ∈ es, e ∈ f.support

private theorem reachable_counts {f : F[X]} {t r i j b c : ℕ}
    (h₀ : f.coeff 0 ≠ 0) (hi : f.coeff i ≠ 0) (hj : f.coeff j ≠ 0)
    (hbc : b+c ≤ t) (hr : b*i + c*j = r) : Reachable f t r := by
  refine ⟨replicate (t-(b+c)) 0 + replicate b i + replicate c j, ?_, ?_, ?_⟩
  · simp only [card_add, card_replicate]; omega
  · simpa [nsmul_eq_mul] using hr
  · intro e he
    rw [Polynomial.mem_support_iff]
    simp only [mem_add, mem_replicate] at he
    rcases he with (⟨_, rfl⟩ | ⟨_, rfl⟩) | ⟨_, rfl⟩
    · exact h₀
    · exact hi
    · exact hj

theorem reachable_zero_one_two {f : F[X]} {t r : ℕ}
    (h₀ : f.coeff 0 ≠ 0) (h₁ : f.coeff 1 ≠ 0) (h₂ : f.coeff 2 ≠ 0)
    (hr : r ≤ 2*t) : Reachable f t r :=
  reachable_counts (b := r%2) (c := r/2) h₀ h₁ h₂ (by omega) (by omega)

theorem reachable_zero_one_three {f : F[X]} {t r : ℕ}
    (h₀ : f.coeff 0 ≠ 0) (h₁ : f.coeff 1 ≠ 0) (h₃ : f.coeff 3 ≠ 0)
    (hr : r < 2*t) : Reachable f t r :=
  reachable_counts (b := r%3) (c := r/3) h₀ h₁ h₃ (by omega) (by omega)

theorem reachable_zero_two_three {f : F[X]} {t r : ℕ}
    (h₀ : f.coeff 0 ≠ 0) (h₂ : f.coeff 2 ≠ 0) (h₃ : f.coeff 3 ≠ 0)
    (hlo : 2 ≤ r) (hhi : r ≤ 3*t) : Reachable f t r := by
  by_cases h : r%3 = 1
  · exact reachable_counts (b := 2) (c := r/3-1) h₀ h₂ h₃ (by omega) (by omega)
  · exact reachable_counts (b := r%3/2) (c := r/3) h₀ h₂ h₃ (by omega) (by omega)

private theorem coeff_above_card (s : Multiset F) (j : ℕ) (hj : s.card < j) :
    (poly s).coeff j = 0 := by
  induction s using Multiset.induction_on generalizing j with
  | empty => simp_all [Polynomial.coeff_one, Nat.ne_of_gt]
  | cons u s ih =>
    obtain _ | j := j
    · omega
    · simp only [card_cons] at hj
      rw [coeff_cons_succ, ih _ (by omega), ih _ (by omega), zero_mul, add_zero]

theorem top_coeff_ne_zero (s : Multiset F) (hs : ∀ u ∈ s, u ≠ 0) :
    (poly s).coeff s.card ≠ 0 := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons u s ih =>
    rw [card_cons, coeff_cons_succ, coeff_above_card _ _ (by omega), zero_add]
    exact mul_ne_zero (ih (fun w hw => hs w (mem_cons_of_mem hw))) (hs u (mem_cons_self _ _))

private theorem cast_card_ne_one {k : ℕ} (hk : 1 < k)
    (hc : ringChar F = 0 ∨ k < ringChar F) : (k : F) ≠ 1 := by
  intro h
  have hh : (k : F) = ((1 : ℕ) : F) := by simpa using h
  rcases hc with hc | hc
  · let _ : CharZero F := (CharP.ringChar_zero_iff_CharZero F).mp hc
    exact (Nat.ne_of_gt hk) (Nat.cast_injective hh)
  · exact (Nat.ne_of_gt hk) (CharP.natCast_injOn_Iio F (ringChar F) hc (by
      change 1 < ringChar F; omega) hh)

/-- Section 5, including the easy degree ranges. In the terminal range of section 4,
keep the original core or replace just one copy of a selected reciprocal by the spare.
For the resulting core the *recomputed* deficit has a t-slot support witness. -/
theorem terminal_exchange [DecidableEq F] (s : Multiset F) (v : F) (t d : ℕ)
    (ht : 2 ≤ t) (hk : s.card ≤ 2*t) (hc : ringChar F = 0 ∨ s.card < ringChar F)
    (hs : ∀ u ∈ s, u ≠ 0) (hv : v ≠ 0) (ha : (poly s).coeff 1 ≠ 0)
    (hcap : ∀ u ∈ s, s.count u ≤ t) (hspare : s.count v < t)
    (hd : d ≤ corePairs t s) (hr : corePairs t s - d ≤ t + s.card - 2) :
    ∃ s' : Multiset F, (s' = s ∨ ∃ u g, s = u ::ₘ g ∧ s' = v ::ₘ g) ∧
      d ≤ corePairs t s' ∧ Reachable (poly s') t (corePairs t s' - d) := by
  have h₀ : (poly s).coeff 0 ≠ 0 := by simp
  by_cases hsmall : corePairs t s - d ≤ t
  · refine ⟨s, Or.inl rfl, hd, ?_⟩
    exact reachable_counts (b := corePairs t s - d) (c := 0) h₀ ha ha (by omega) (by omega)
  by_cases hbig : s.card ≤ corePairs t s - d
  · refine ⟨s, Or.inl rfl, hd, ?_⟩
    exact reachable_counts (b := corePairs t s - d - s.card) (c := 1) h₀ ha
      (top_coeff_ne_zero s hs) (by omega) (by omega)
  by_cases h₂ : (poly s).coeff 2 = 0
  swap
  · exact ⟨s, Or.inl rfl, hd, reachable_zero_one_two h₀ ha h₂ (by omega)⟩
  by_cases h₃ : (poly s).coeff 3 = 0
  swap
  · exact ⟨s, Or.inl rfl, hd, reachable_zero_one_three h₀ ha h₃ (by omega)⟩
  obtain ⟨u, hu, huv, hua⟩ := exists_exchange_slot s v hv ha (cast_card_ne_one (by omega) hc) h₂
  have hu0 := hs u hu
  have hcu := hcap u hu
  obtain ⟨g, rfl⟩ : ∃ g, s = u ::ₘ g := ⟨s.erase u, (cons_erase hu).symm⟩
  have hdiff := corePairs_exchange t g u v
  rw [count_cons_self] at hcu
  rw [count_cons_of_ne huv.symm] at hspare
  have hc₂ := sub_ne_zero.mpr huv.symm
  have hc₁ := sub_ne_zero.mpr hua.symm
  obtain ⟨hQ,hC⟩ := exchange_coefficients g u v h₂ h₃
  have hQ' : (poly (v ::ₘ g)).coeff 2 ≠ 0 := hQ ▸ mul_ne_zero hc₂ hc₁
  have hC' : (poly (v ::ₘ g)).coeff 3 ≠ 0 :=
    hC ▸ mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr hu0) hc₂) hc₁
  refine ⟨v ::ₘ g, Or.inr ⟨u, g, rfl, rfl⟩, by omega, ?_⟩
  exact reachable_zero_two_three (by simp) hQ' hC' (by omega) (by omega)


/-- The product f(X₀)⋯f(Xₜ₋₁) with one genuine variable per slot. -/
noncomputable def independentProduct (f : F[X]) (t : ℕ) : MvPolynomial (Fin t) F :=
  ∏ i : Fin t, f.eval₂ MvPolynomial.C (MvPolynomial.X i)

/-- With separate variables the coefficient is the product, not a sum that can cancel. -/
theorem coeff_independentProduct {t : ℕ} (f : F[X]) (d : Fin t →₀ ℕ) :
    (independentProduct f t).coeff d = ∏ i, f.coeff (d i) := by
  classical
  unfold independentProduct
  simp_rw [Polynomial.eval₂_eq_sum, Polynomial.sum]
  rw [Finset.prod_univ_sum, MvPolynomial.coeff_sum]
  simp_rw [Finset.prod_mul_distrib, ← map_prod, MvPolynomial.coeff_C_mul,
    MvPolynomial.coeff_prod_X_pow]
  rw [Finset.sum_eq_single (d : Fin t → ℕ)]
  · have he : d = Finsupp.indicator Finset.univ (fun i _ => d i) := by
      ext i; simp [Finsupp.indicator_apply]
    rw [if_pos he, mul_one]
  · intro b _ hbd
    have hn : d ≠ Finsupp.indicator Finset.univ (fun i _ => b i) := by
      intro he
      apply hbd
      funext i
      simpa [Finsupp.indicator_apply] using (DFunLike.congr_fun he i).symm
    simp [hn]
  · intro h
    obtain ⟨i, hi⟩ : ∃ i, f.coeff (d i) = 0 := by
      by_contra! hall
      exact h (Fintype.mem_piFinset.mpr (fun i => Polynomial.mem_support_iff.mpr (hall i)))
    have hz : (∏ i, f.coeff (d i)) = 0 := Finset.prod_eq_zero (Finset.mem_univ i) hi
    simp [hz]

/-- A t-slot reachable degree yields an actual nonzero multivariate coefficient
of that total degree. There is no restriction on the characteristic here. -/
theorem Reachable.exists_coefficient {f : F[X]} {t r : ℕ} (h : Reachable f t r) :
    ∃ d : Fin t →₀ ℕ, (∑ i, d i) = r ∧ (independentProduct f t).coeff d ≠ 0 := by
  obtain ⟨es, hcard, hsum, hsupp⟩ := h
  obtain rfl : es.toList.length = t := es.length_toList.trans hcard
  let d : Fin es.toList.length →₀ ℕ := Finsupp.equivFunOnFinite.symm es.toList.get
  have de (i : Fin es.toList.length) : d i = es.toList.get i := rfl
  have hd : ∀ i, d i ∈ f.support := fun i => hsupp _ (Multiset.mem_toList.mp (List.get_mem ..))
  refine ⟨d, ?_, ?_⟩
  · simp_rw [de]
    rw [← List.sum_ofFn, List.ofFn_get, Multiset.sum_toList, hsum]
  · rw [coeff_independentProduct f d]
    exact Finset.prod_ne_zero_iff.mpr (fun i _ => Polynomial.mem_support_iff.mp (hd i))

#print axioms exists_exchange_slot
#print axioms exchange_coefficients
#print axioms corePairs_exchange
#print axioms corePairs_reciprocals
#print axioms reachable_zero_two_three
#print axioms coeff_independentProduct
#print axioms Reachable.exists_coefficient
#print axioms terminal_exchange

end SunWeightedEH.Exchange
