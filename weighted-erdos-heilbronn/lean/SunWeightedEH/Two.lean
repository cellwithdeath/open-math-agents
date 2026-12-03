import Mathlib.Combinatorics.Nullstellensatz
import Mathlib.Algebra.CharP.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Fin.Tuple.Embedding
import Mathlib.Algebra.BigOperators.Fin

/-!
# Binary weighted restricted sums, non-opposite coefficients

The `n = 2`, `a + b ≠ 0` branch of Conjecture 1.1 in Sun–Zhao,
*Linear extension of the Erdős–Heilbronn conjecture*. The proof works over
any field and does not require excluding characteristic three.
-/

namespace SunWeightedEH.Two

open MvPolynomial

variable {F : Type*} [Field F]

/-- The binary restricted sumset of `A`, with ordered coefficients `a,b`. -/
noncomputable def sums (A : Finset F) (a b : F) : Finset F := by
  classical
  exact ((A ×ˢ A).filter (fun z => z.1 ≠ z.2)).image (fun z => a*z.1 + b*z.2)

@[simp] theorem mem_sums {A : Finset F} {a b z : F} :
    z ∈ sums A a b ↔ ∃ x ∈ A, ∃ y ∈ A, x ≠ y ∧ a*x + b*y = z := by
  classical
  simp only [sums, Finset.mem_image, Finset.mem_filter, Finset.mem_product, Prod.exists]
  grind

/-- Interface to the `Fin 2 ↪ A` presentation of the paper's sumset. -/
theorem mem_sums_embedding (A : Finset F) (w : Fin 2 → F) (z : F) :
    z ∈ sums A (w 0) (w 1) ↔ ∃ e : Fin 2 ↪ A, (∑ i, w i * (e i : F)) = z := by
  rw [mem_sums]
  constructor
  · rintro ⟨x,hx,y,hy,hxy,hz⟩
    have hne : (⟨x,hx⟩ : A) ≠ ⟨y,hy⟩ := fun h => hxy (congrArg Subtype.val h)
    refine ⟨Function.Embedding.embFinTwo hne, ?_⟩
    rw [Fin.sum_univ_two]
    exact hz
  · rintro ⟨e,hz⟩
    refine ⟨_,(e 0).property,_,(e 1).property,?_,?_⟩
    · exact fun h => Fin.zero_ne_one (e.injective (Subtype.ext h))
    · rwa [Fin.sum_univ_two] at hz

private abbrev P (F : Type*) [Field F] := MvPolynomial Bool F
private noncomputable def idx (i j : ℕ) : Bool →₀ ℕ := Finsupp.single true i + Finsupp.single false j

private lemma idx_deg (i j : ℕ) : (idx i j).degree = i+j := by
  simp [idx, Finsupp.degree_single]

private noncomputable def vanish (S : Finset F) : P F := ∏ z ∈ S, (X true + X false - C z)

private lemma vanish_deg (S : Finset F) : (vanish S).totalDegree ≤ S.card := by
  apply (totalDegree_finsetProd ..).trans
  calc
    _ ≤ ∑ _z ∈ S, 1 := by
      apply Finset.sum_le_sum
      intro z _
      apply (totalDegree_sub_C_le ..).trans
      exact (totalDegree_add ..).trans (by simp)
    _ = _ := by simp

/-- Normalized top coefficients, in a form that does not divide by factorials. -/
private def top (H : P F) (d : ℕ) : Prop := ∀ i j : ℕ, i+j = d →
  (i.factorial : F)*j.factorial*H.coeff (idx i j) = d.factorial

private lemma shiftX {H : P F} {d : ℕ} (h : top H d) (i j : ℕ) (hd : i+j = d+1) :
    (i.factorial : F)*j.factorial*(X true * H).coeff (idx i j) = i*(d.factorial : F) := by
  cases i with
  | zero => simp [coeff_X_mul', Finsupp.mem_support_iff, idx]
  | succ i =>
    have he : idx (i+1) j = Finsupp.single true 1 + idx i j := by
      ext k; cases k <;> simp [idx, Nat.add_comm]
    rw [he, coeff_X_mul, Nat.factorial_succ, Nat.cast_mul]
    calc
      _ = ((i+1 : ℕ) : F) * ((i.factorial : F)*j.factorial*H.coeff (idx i j)) := by ring
      _ = _ := by rw [h i j (by omega)]

private lemma shiftY {H : P F} {d : ℕ} (h : top H d) (i j : ℕ) (hd : i+j = d+1) :
    (i.factorial : F)*j.factorial*(X false * H).coeff (idx i j) = j*(d.factorial : F) := by
  cases j with
  | zero => simp [coeff_X_mul', Finsupp.mem_support_iff, idx]
  | succ j =>
    have he : idx i (j+1) = Finsupp.single false 1 + idx i j := by
      ext k; cases k <;> simp [idx, Nat.add_comm]
    rw [he, coeff_X_mul, Nat.factorial_succ, Nat.cast_mul]
    calc
      _ = ((j+1 : ℕ) : F) * ((i.factorial : F)*j.factorial*H.coeff (idx i j)) := by ring
      _ = _ := by rw [h i j (by omega)]

private lemma vanish_top (S : Finset F) : top (vanish S) S.card := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    intro i j h
    simp only [Finset.card_empty] at h
    obtain ⟨rfl, rfl⟩ := Nat.add_eq_zero_iff.mp h
    simp [vanish, idx]
  | @insert z S hz ih =>
    intro i j hij
    rw [Finset.card_insert_of_notMem hz] at hij ⊢
    have hzero : (vanish S).coeff (idx i j) = 0 := by
      apply coeff_eq_zero_of_totalDegree_lt
      change (vanish S).totalDegree < (idx i j).degree
      rw [idx_deg, hij]
      exact Nat.lt_succ_of_le (vanish_deg S)
    have hinsert : vanish (insert z S) = (X true + X false - C z) * vanish S := by
      simp [vanish, hz]
    rw [hinsert, sub_mul, add_mul, coeff_sub, coeff_add, coeff_C_mul, hzero,
        mul_zero, sub_zero, mul_add, shiftX ih i j hij, shiftY ih i j hij, ← add_mul,
        ← Nat.cast_add, hij, Nat.factorial_succ, Nat.cast_mul]

private noncomputable def testPoly (a b : F) (S : Finset F) : P F :=
  (C b * X true - C a * X false) * vanish S

private lemma testPoly_coeff (a b : F) (S : Finset F) (i j : ℕ) (hij : i+j=S.card+1) :
    (i.factorial : F)*j.factorial*(testPoly a b S).coeff (idx i j) =
      (b*i-a*j)*S.card.factorial := by
  rw [testPoly, sub_mul, mul_assoc (C b), mul_assoc (C a), coeff_sub, coeff_C_mul, coeff_C_mul]
  have hx := shiftX (vanish_top S) i j hij
  have hy := shiftY (vanish_top S) i j hij
  linear_combination b*hx - a*hy

private lemma testPoly_deg (a b : F) (S : Finset F) :
    (testPoly a b S).totalDegree ≤ S.card+1 := by
  apply (totalDegree_mul ..).trans
  rw [Nat.add_comm S.card]
  refine Nat.add_le_add ((totalDegree_sub ..).trans (max_le ?_ ?_)) (vanish_deg S)
  all_goals exact (totalDegree_mul ..).trans (by simp)

private lemma adjacent {a b : F} (h : a+b ≠ 0) {m d : ℕ} (hd : d < 2*m-3) :
    ∃ i j : ℕ, i+j = d+1 ∧ i < m ∧ j < m ∧ b*i-a*j ≠ 0 := by
  let r := min d (m-2)
  let s := d-r
  have hr : r ≤ m-2 := Nat.min_le_right ..
  have hs : s ≤ m-2 := by dsimp [s,r]; omega
  have hrs : r+s = d := by dsimp [s,r]; omega
  by_cases h₁ : b*(r+1 : ℕ)-a*s = 0
  · refine ⟨r,s+1,by omega,by omega,by omega,?_⟩
    intro h₂
    apply h
    push_cast at h₁ h₂
    linear_combination h₁ - h₂
  · exact ⟨r+1,s,by omega,by omega,by omega,h₁⟩

private lemma factorial_nonzero (d : ℕ) (h : ringChar F = 0 ∨ d < ringChar F) :
    (d.factorial : F) ≠ 0 := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Nat.factorial_succ, Nat.cast_mul]
    apply mul_ne_zero _ (ih (by omega))
    intro hz
    have hdiv := (ringChar.spec F _).mp hz
    rcases h with hp|hp
    · simp [hp] at hdiv
    · exact hp.not_ge (Nat.le_of_dvd (Nat.succ_pos _) hdiv)

/-- Target-size form: `k ≤ 2|A|−3` and `k ≤ p` (the latter only in positive
characteristic) suffice. `a,b` need not be distinct. -/
theorem card_sums_ge (A : Finset F) {a b : F} (ha : a ≠ 0) (hb : b ≠ 0)
    (hab : a+b ≠ 0) (k : ℕ) (hk : k ≤ 2*A.card-3)
    (hp : ringChar F = 0 ∨ k ≤ ringChar F) : k ≤ (sums A a b).card := by
  classical
  let S := sums A a b
  change k ≤ S.card
  by_contra! hlt
  obtain ⟨i,j,hij,hi,hj,hnz⟩ := adjacent hab (hlt.trans_le hk)
  have hfac := factorial_nonzero (F := F) S.card (by omega)
  have hcoeff : (testPoly a b S).coeff (idx i j) ≠ 0 := by
    intro h0
    have he := testPoly_coeff a b S i j hij
    rw [h0, mul_zero] at he
    exact mul_ne_zero hnz hfac he.symm
  have hdeg : (testPoly a b S).totalDegree = (idx i j).degree := by
    apply le_antisymm
    · rw [idx_deg,hij]; exact testPoly_deg ..
    · exact le_totalDegree (mem_support_iff.mpr hcoeff)
  let grid : Bool → Finset F := fun t => if t then A.image (a*·) else A.image (b*·)
  have hsize : ∀ t, (idx i j) t < (grid t).card := by
    rintro (_|_)
    · simpa [idx,grid,Finset.card_image_of_injective _ (mul_right_injective₀ hb)] using hj
    · simpa [idx,grid,Finset.card_image_of_injective _ (mul_right_injective₀ ha)] using hi
  obtain ⟨v,hv,hvne⟩ := combinatorial_nullstellensatz_exists_eval_nonzero
    _ _ hcoeff hdeg grid hsize
  have hleft : v true ∈ A.image (a*·) := hv true
  have hright : v false ∈ A.image (b*·) := hv false
  obtain ⟨x,hx,hex⟩ := Finset.mem_image.mp hleft
  obtain ⟨y,hy,hey⟩ := Finset.mem_image.mp hright
  apply hvne
  simp only [testPoly, vanish, map_mul, map_sub, eval_C, eval_X, map_add, map_prod,
    ← hex, ← hey]
  apply mul_eq_zero.mpr
  by_cases heq : x = y
  · left; rw [heq]; ring
  · right
    apply Finset.prod_eq_zero (i := a*x+b*y)
    · exact mem_sums.mpr ⟨x,hx,y,hy,heq,rfl⟩
    · simp

/-- The full non-opposite binary inequality. A zero `ringChar` denotes
characteristic zero, so in that case no characteristic cap is taken. -/
theorem nonopposite (A : Finset F) {a b : F} (ha : a ≠ 0) (hb : b ≠ 0)
    (hab : a+b ≠ 0) :
    (if ringChar F = 0 then 2*A.card-3 else min (ringChar F) (2*A.card-3)) ≤
      (sums A a b).card := by
  split_ifs with h
  · exact card_sums_ge A ha hb hab _ le_rfl (.inl h)
  · exact card_sums_ge A ha hb hab _ (min_le_right ..) (.inr (min_le_left ..))

#print axioms nonopposite

end SunWeightedEH.Two
