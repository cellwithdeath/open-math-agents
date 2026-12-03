import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Multiset
import Mathlib.Data.Multiset.Powerset
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Algebra.CharP.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Selecting and shrinking the central core (candidate manuscript, §4)
The multiset consists of slot labels (in the application, the nonzero reciprocals).
Equal labels retain all their occurrences. `paddedPairs t s` includes the `t` zero slots.
-/
namespace SunWeightedEH.Core
open Multiset Polynomial
open scoped Polynomial
variable {α F : Type*}

section Counts
variable [DecidableEq α]

/-- Number of occurrences different from the proposed label. -/
def others (s : Multiset α) (u : α) : ℕ := s.countP (u ≠ ·)

lemma others_add_count (s : Multiset α) (u : α) : others s u + s.count u = s.card := by
  simpa [others, Multiset.count, Nat.add_comm] using
    (Multiset.card_eq_countP_add_countP (u = ·) s).symm

private lemma sum_test (s : Multiset α) (u : α) :
    (s.map (fun v => if v ≠ u then 1 else 0)).sum = others s u := by
  induction s using Multiset.induction_on with
  | empty => simp [others]
  | cons a s ih =>
    rw [map_cons, sum_cons, ih]; by_cases h : a = u <;> simp_all [others, eq_comm, Nat.add_comm]

/-- Number of ordered unlike pairs, equivalently the sum of the degrees. -/
def directed (s : Multiset α) : ℕ := (s.map (others s)).sum

lemma directed_cons (s : Multiset α) (u : α) :
    directed (u ::ₘ s) = directed s + 2 * others s u := by
  have h (v : α) : others (u ::ₘ s) v = others s v + if v ≠ u then 1 else 0 :=
    countP_cons _ _ _
  simp only [directed, map_cons, sum_cons, h, ne_self_iff_false, if_false, Nat.add_zero]
  rw [sum_map_add, sum_test]; omega

/-- Number of unordered unlike pairs; each counted edge occurs in both orientations. -/
def unlikePairs (s : Multiset α) : ℕ := directed s / 2

lemma twice_unlikePairs (s : Multiset α) : 2 * unlikePairs s = directed s := by
  induction s using Multiset.induction_on with
  | empty => simp [unlikePairs, directed]
  | cons u s ih => simp only [unlikePairs, directed_cons] at *; omega

lemma unlikePairs_cons (s : Multiset α) (u : α) :
    unlikePairs (u ::ₘ s) = unlikePairs s + others s u := by
  have h := twice_unlikePairs (u ::ₘ s); rw [directed_cons, ← twice_unlikePairs s] at h; omega

/-- Total number of unlike pairs after padding by `t` zeros; assumes nonzero selected labels
in the application. -/
def paddedPairs (t : ℕ) (s : Multiset α) : ℕ := t*s.card + unlikePairs s

/-- Exact change, with the multiplicity and the slot count taken *before* deletion. -/
theorem delete_cost (s : Multiset α) (u : α) (t : ℕ) :
    paddedPairs t (u ::ₘ s) = paddedPairs t s +
      (t + (u ::ₘ s).card - (u ::ₘ s).count u) := by
  simp only [paddedPairs, unlikePairs_cons, card_cons, count_cons_self, Nat.mul_add, Nat.mul_one]
  have := others_add_count s u; omega

/-- The degree-sum lower bound; in particular `k=2t` forces at least `t²` unlike pairs. -/
theorem cap_bound (s : Multiset α) (t : ℕ) (hc : ∀ u, s.count u ≤ t) :
    s.card * (s.card-t) ≤ 2 * unlikePairs s := by
  have h := Multiset.sum_map_le_sum_map (s := s) (fun _ => s.card-t) (others s) (by
    intro u _; have := others_add_count s u; have := hc u; omega)
  simpa [twice_unlikePairs, directed] using h

/-- A multiset is monochromatic when there is a label shared by all its slots. -/
def Uniform (s : Multiset α) : Prop := ∃ u, ∀ v ∈ s, v = u

/-- A nonconstant selection of `k` slots has at least `k-1` unlike pairs.
Induct by adding one slot: if the old slots have just one label, the new slot
must differ from all of them; otherwise it differs from at least one. -/
theorem nonuniform_bound [Nonempty α] (s : Multiset α) (h : ¬ Uniform s) :
    s.card - 1 ≤ unlikePairs s := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons u s ih =>
    rw [card_cons, unlikePairs_cons]
    by_cases hm : Uniform s
    · obtain ⟨v, hv⟩ := hm
      have huv : u ≠ v := by
        intro he; apply h; exact ⟨v, by simpa [he] using hv⟩
      have hb : others s u = s.card := countP_eq_card.mpr (fun x hx => (hv x hx) ▸ huv)
      omega
    · have hh := ih hm
      have hp : 0 < others s u := by
        apply countP_pos.mpr; by_contra! H; exact hm ⟨u, by simpa [eq_comm] using H⟩
      omega

/-- Concrete pair-count interface: the half degree sum counts exactly the nodup two-slot
submultisets, with all position multiplicities. The RHS is the count used in §5. -/
theorem unlikePairs_eq_powersetCard (s : Multiset α) :
    unlikePairs s = (s.powersetCard 2).countP Multiset.Nodup := by
  induction s using Multiset.induction_on with
  | empty => rw [show (2 : ℕ) = 1+1 by rfl, powersetCard_zero_right]; simp [unlikePairs, directed]
  | cons u s ih =>
    rw [unlikePairs_cons, ih, powersetCard_cons, countP_add, powersetCard_one,
      countP_map, ← countP_eq_card_filter, countP_map, ← countP_eq_card_filter]
    congr 1
    apply countP_congr rfl
    intro x _; simp

end Counts

section Selection
variable [Field F] [DecidableEq F]

/-- This is definitionally the multiset product used for the §5 exchange. -/
noncomputable def slotPoly (s : Multiset F) : F[X] := (s.map (fun u => 1 + X*C u)).prod

omit [DecidableEq F] in
lemma slotPoly_cons (u : F) (s : Multiset F) : slotPoly (u ::ₘ s) = (1 + X*C u) * slotPoly s := by simp [slotPoly]

omit [DecidableEq F] in
@[simp] theorem slotPoly_coeff_zero (s : Multiset F) : (slotPoly s).coeff 0 = 1 := by
  induction s using Multiset.induction_on with
  | empty => simp [slotPoly, coeff_one]
  | cons u s ih =>
    rw [slotPoly_cons]
    simp [mul_coeff_zero, ih]

omit [DecidableEq F] in
@[simp] theorem slotPoly_coeff_one (s : Multiset F) : (slotPoly s).coeff 1 = s.sum := by
  induction s using Multiset.induction_on with
  | empty => simp [slotPoly, coeff_one]
  | cons u s ih =>
    rw [slotPoly_cons]
    simp [mul_coeff_one, ih, coeff_one, coeff_X, add_comm]

omit [Field F] in
lemma not_uniform_of_cap {s : Multiset F} {t : ℕ} (hc : ∀ u, s.count u ≤ t)
    (hk : t < s.card) : ¬ Uniform s := by
  rintro ⟨u, hu⟩
  have he := (count_eq_card.mpr (fun x hx => (hu x hx).symm) : s.count u = s.card)
  have := hc u; omega

omit [DecidableEq F] in
/-- Omitting one occurrence preserves nonzero linear coefficient even if the old sum was zero. -/
theorem omit_for_linear {s : Multiset F} (hm : ¬ Uniform s) :
    ∃ u q, s = u ::ₘ q ∧ u ≠ s.sum ∧ q.sum ≠ 0 := by
  have : ∃ u ∈ s, u ≠ s.sum := by
    by_contra! h; exact hm ⟨s.sum, h⟩
  obtain ⟨u, hu, hne⟩ := this
  obtain ⟨q, rfl⟩ := exists_cons_of_mem hu
  refine ⟨u, q, rfl, hne, ?_⟩
  intro h; exact hne (by simp [h])

/-- Every selection of the starting size already has sufficient pair budget. -/
theorem start_budget (s : Multiset F) {n t : ℕ} (_ht : 2 ≤ t) (hn : t+2 ≤ n)
    (hcentral : n ≤ 3*t) (hk : s.card = min (n-1) (2*t)) (hc : ∀ u, s.count u ≤ t) :
    n*t ≤ paddedPairs t s := by
  unfold paddedPairs
  by_cases h : n-1 ≤ 2*t
  · rw [min_eq_left h] at hk
    have hb := nonuniform_bound s (not_uniform_of_cap hc (by omega))
    have he : n = s.card+1 := by omega
    have hh : t ≤ unlikePairs s := by omega
    rw [he]; nlinarith
  · rw [min_eq_right (by omega : 2*t ≤ n-1)] at hk
    have hb := cap_bound s t hc
    rw [show s.card-t = t by omega, hk] at hb
    rw [hk]; have hh := Nat.mul_le_mul_right t hcentral; nlinarith

omit [Field F] [DecidableEq F] in
/-- Extract a genuine sized submultiset; repetitions are not collapsed. -/
theorem select_size (S : Multiset F) {k : ℕ} (h : k ≤ S.card) :
    ∃ s ≤ S, s.card = k := by
  have hpos : 0 < (S.powersetCard k).card := by rw [card_powersetCard]; exact Nat.choose_pos h
  obtain ⟨s, hs⟩ := card_pos_iff_exists_mem.mp hpos
  exact ⟨s, mem_powersetCard.mp hs⟩

/-- Start with a genuine spare occurrence. This is stronger than merely finding a label in
`S`: `v ::ₘ s ≤ S` reserves one additional occurrence even when `v ∈ s`. -/
theorem start_core (S : Multiset F) {n t : ℕ} (hN : S.card = n) (ht : 2 ≤ t)
    (hn : t+2 ≤ n) (hcentral : n ≤ 3*t) (hc : ∀ u, S.count u ≤ t) :
    ∃ v s, v ::ₘ s ≤ S ∧ s.card = min (n-1) (2*t) ∧ s.sum ≠ 0 ∧ n*t ≤ paddedPairs t s := by
  let k := min (n-1) (2*t)
  have hk : k+1 ≤ S.card := by dsimp [k]; omega
  obtain ⟨z, hz, hsize⟩ := select_size S hk
  have capz (u : F) := (count_le_of_le u hz).trans (hc u)
  have hbig : t < z.card := by dsimp [k] at hsize; omega
  obtain ⟨v, s, rfl, _, hsum⟩ := omit_for_linear (not_uniform_of_cap capz hbig)
  have he : s.card = k := by simpa using hsize
  have caps (u : F) := (count_le_count_cons u v s).trans (capz u)
  exact ⟨v, s, hz, he, hsum, start_budget s ht hn hcentral he caps⟩

/-- A trace permits only manuscript deletion steps, not arbitrary submultiset selection. -/
inductive Peel (t d : ℕ) : Multiset F → Multiset F → Prop where
  | stop (s) : Peel t d s s
  | drop {u s z} : ¬ Uniform (u ::ₘ s) → u ≠ (u ::ₘ s).sum →
      d + t + s.card ≤ paddedPairs t (u ::ₘ s) → Peel t d s z → Peel t d (u ::ₘ s) z

/-- Every legal choice of the occurrence to drop keeps both invariants, not just the
particular choice in `shrink`. The budget test uses the pre-deletion size minus one. -/
theorem delete_invariants (s : Multiset F) (u : F) (t d : ℕ)
    (hu : u ≠ (slotPoly (u ::ₘ s)).coeff 1) (hd : d+t+s.card ≤ paddedPairs t (u ::ₘ s)) :
    (slotPoly s).coeff 1 ≠ 0 ∧ d ≤ paddedPairs t s := by
  rw [slotPoly_coeff_one] at hu ⊢
  constructor
  · intro hz; exact hu (by simp [hz])
  · have he := delete_cost s u t
    simp only [card_cons, count_cons_self] at he
    omega

/-- Follow legal deletions, decreasing the number of slots. Every returned terminal selection
still has a nonzero linear term and can afford the requested degree. -/
theorem shrink (s : Multiset F) (t d : ℕ) (hs : s.sum ≠ 0) (hd : d ≤ paddedPairs t s) :
    ∃ z, Peel t d s z ∧ z ≤ s ∧ z.sum ≠ 0 ∧ d ≤ paddedPairs t z ∧
      (Uniform z ∨ paddedPairs t z - d ≤ t+z.card-2) := by
  by_cases hm : Uniform s
  · exact ⟨s, .stop s, le_rfl, hs, hd, Or.inl hm⟩
  by_cases hlow : paddedPairs t s - d ≤ t+s.card-2
  · exact ⟨s, .stop s, le_rfl, hs, hd, Or.inr hlow⟩
  obtain ⟨u, q, rfl, hu, hq⟩ := omit_for_linear hm
  have hstep : d+t+q.card ≤ paddedPairs t (u ::ₘ q) := by simp only [card_cons] at hlow; omega
  have hbudget := (delete_invariants q u t d (by simpa using hu) hstep).2
  obtain ⟨z, hz, hsub, ha, hD, hend⟩ := shrink q t d hq hbudget
  exact ⟨z, .drop hm hu hstep hz, hsub.trans (le_cons_self q u), ha, hD, hend⟩
termination_by s.card
decreasing_by subst_vars; simp_all only [card_cons]; omega

/-- Section 4, with an actual deletion trace from a maximal starting core and a spare
occurrence that remains available after termination. No primality assumption is needed. -/
theorem central_core (S : Multiset F) {n t d : ℕ} (hN : S.card = n) (ht : 2 ≤ t)
    (hn : t+2 ≤ n) (hcentral : n ≤ 3*t) (hc : ∀ u, S.count u ≤ t) (hd : d ≤ n*t) :
    ∃ v s z, v ::ₘ s ≤ S ∧ s.card = min (n-1) (2*t) ∧ (slotPoly s).coeff 1 ≠ 0 ∧
      n*t ≤ paddedPairs t s ∧ Peel t d s z ∧ z ≤ s ∧ v ::ₘ z ≤ S ∧ z.card ≤ 2*t ∧
      (slotPoly z).coeff 1 ≠ 0 ∧ d ≤ paddedPairs t z ∧
      (Uniform z ∨ paddedPairs t z - d ≤ t+z.card-2) := by
  obtain ⟨v,s,hv,hk,ha,hb⟩ := start_core S hN ht hn hcentral hc
  obtain ⟨z,htr,hsub,hz,hD,hend⟩ := shrink s t d ha (hd.trans hb)
  have hzcard := card_le_card hsub
  exact ⟨v,s,z,hv,hk,by simpa using ha,hb,htr,hsub,(cons_le_cons v hsub).trans hv,
    by omega,by simpa using hz,hD,hend⟩

omit [Field F] in
/-- In the uniform branch there are no unlike pairs internal to the nonzero slots. -/
theorem paddedPairs_uniform (s : Multiset F) (t : ℕ) (hm : Uniform s) :
    paddedPairs t s = t * s.card := by
  obtain ⟨u, hu⟩ := hm
  have h (k : ℕ) : unlikePairs (replicate k u) = 0 := by
    induction k with
    | zero => simp [unlikePairs, directed]
    | succ k ih =>
      rw [replicate_succ, unlikePairs_cons, ih, zero_add]
      exact countP_eq_zero.mpr (fun x hx => fun hn => hn (eq_of_mem_replicate hx).symm)
  have hz : unlikePairs s = 0 := (congrArg unlikePairs (eq_replicate_of_mem hu)).trans (h _)
  simp [paddedPairs, hz]

omit [DecidableEq F] in
/-- In characteristic zero or above the selected size, a uniform nonzero label gives support
at every exponent from `0` to the selected size. This concerns an arbitrary field. -/
theorem uniform_support (s : Multiset F) (hm : Uniform s) (hs : ∀ u ∈ s, u ≠ 0)
    (hc : ringChar F = 0 ∨ s.card < ringChar F) (j : ℕ) (hj : j ≤ s.card) :
    j ∈ (slotPoly s).support := by
  classical
  by_cases hzero : s = 0
  · subst s; simp only [card_zero, Nat.le_zero] at hj; subst j
    apply mem_support_iff.mpr; simp
  obtain ⟨u, hu⟩ := hm
  obtain ⟨v, hv⟩ := card_pos_iff_exists_mem.mp (card_pos.mpr hzero)
  have hu0 : u ≠ 0 := (hu v hv) ▸ hs v hv
  have hf : slotPoly s = (1 + X * C u)^s.card := calc
    _ = slotPoly (replicate s.card u) := congrArg slotPoly (eq_replicate_of_mem hu)
    _ = _ := by simp [slotPoly, map_replicate, prod_replicate]
  have hfactor : (1 + X * C u : F[X]) = C u * (X + C u⁻¹) := by
    rw [mul_add, ← map_mul, mul_inv_cancel₀ hu0, map_one]; ring
  have hbin : (s.card.choose j : F) ≠ 0 := by
    rcases hc with hc | hc
    · intro he; have hdiv := (ringChar.spec F _).mp he
      rw [hc, zero_dvd_iff] at hdiv; exact (Nat.choose_pos hj).ne' hdiv
    · have hp := (CharP.char_is_prime_or_zero F (ringChar F)).resolve_right (by omega)
      exact (CharP.cast_eq_zero_iff F (ringChar F) _).not.mpr
        (hp.coprime_iff_not_dvd.mp (hp.coprime_choose_of_lt hc hj))
  apply mem_support_iff.mpr
  rw [hf, hfactor, mul_pow, ← map_pow, coeff_C_mul, coeff_X_add_C_pow]
  exact mul_ne_zero (pow_ne_zero _ hu0) (mul_ne_zero (pow_ne_zero _ (inv_ne_zero hu0)) hbin)

/-- All integers up to `t*k` are sums of exactly `t` integers in `[0,k]`. -/
theorem split_bounded (t k r : ℕ) (hr : r ≤ t*k) :
    ∃ es : Multiset ℕ, es.card = t ∧ es.sum = r ∧ ∀ e ∈ es, e ≤ k := by
  induction t generalizing r with
  | zero =>
    have : r = 0 := by simpa using hr
    subst r; exact ⟨0, rfl, rfl, by simp⟩
  | succ t ih =>
    rw [Nat.succ_mul] at hr
    obtain ⟨es, hlen, hsum, hem⟩ := ih (r - min r k) (by omega)
    refine ⟨min r k ::ₘ es, by simp [hlen], by simp [hsum], ?_⟩
    intro e he; rcases mem_cons.mp he with rfl|he
    · exact min_le_right _ _
    · exact hem _ he

/-- The uniform terminal case already solves the independent-factor support test,
without an exchange. No assumption on the size of the field itself is used. -/
theorem uniform_certificate (s : Multiset F) (t d : ℕ) (hm : Uniform s)
    (hs : ∀ u ∈ s, u ≠ 0) (hc : ringChar F = 0 ∨ s.card < ringChar F) :
    ∃ es : Multiset ℕ, es.card = t ∧ es.sum = paddedPairs t s - d ∧
      ∀ e ∈ es, e ∈ (slotPoly s).support := by
  rw [paddedPairs_uniform s t hm]
  obtain ⟨es, hlen, hsum, hem⟩ := split_bounded t s.card (t*s.card-d) (Nat.sub_le ..)
  exact ⟨es, hlen, hsum, fun e he => uniform_support s hm hs hc _ (hem _ he)⟩

#print axioms delete_cost
#print axioms start_core
#print axioms shrink
#print axioms central_core
#print axioms uniform_certificate

end Selection
end SunWeightedEH.Core