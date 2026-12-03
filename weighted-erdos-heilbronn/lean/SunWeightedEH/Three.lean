import SunWeightedEH.Statement
import SunWeightedEH.Two
import Mathlib.Algebra.MvPolynomial.Coeff
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Data.Nat.Factorial.Cast
import Mathlib.Tactic.FinCases

/-! # Sun–Zhao: the falling-factorial coefficient test and arity three

The grid argument is the scaled-variable proof of Theorem 1.2 in
Sun and Zhao, *Linear extension of the Erdős–Heilbronn conjecture*, §2.
The coefficient identity is valid in every arity; it uses no division by factorials.
-/

namespace SunWeightedEH.Three
open Finset MvPolynomial
noncomputable section
variable {F : Type*} [Field F] {n : ℕ}

private abbrev P (F : Type*) [Field F] (n : ℕ) := MvPolynomial (Fin n) F
private def idx (t : Fin n → ℕ) : Fin n →₀ ℕ := Finsupp.equivFunOnFinite.symm t
private def L (F : Type*) [Field F] (n : ℕ) : P F n := ∑ i, X i
private def G (S : Finset F) (n : ℕ) : P F n := ∏ c ∈ S, (L F n - C c)
private def V (u : Fin n → F) : P F n :=
  (Matrix.of fun j i : Fin n => (C (u i)*X i) ^ j.val).det

/-- Sun–Zhao's coefficient matrix, transposed: rows are powers, columns are slots. -/
def fallMatrix (u : Fin n → F) (t : Fin n → ℕ) : Matrix (Fin n) (Fin n) F :=
  Matrix.of fun j i => (t i).descFactorial j.val * u i ^ j.val

private lemma Ldeg : (L F n).totalDegree ≤ 1 := by
  apply totalDegree_finsetSum_le; simp

private lemma Gdeg (S : Finset F) : (G S n).totalDegree ≤ S.card := by
  apply (totalDegree_finsetProd ..).trans
  calc
    _ ≤ ∑ _ ∈ S, 1 := sum_le_sum fun i _ => (totalDegree_sub_C_le ..).trans Ldeg
    _ = _ := by simp

private lemma pow_coeff (t : Fin n → ℕ) (d : ℕ) (h : ∑ i, t i = d) :
    (L F n ^ d).coeff (idx t) = (Nat.multinomial univ t : F) := by
  rw [L, coeff_sum_X_pow_of_fintype]
  have hs : (idx t).sum (fun _ m => m) = d := by rw [Finsupp.sum_fintype]; exact h; simp
  rw [if_pos hs, ← Finsupp.multinomial_of_support_subset (subset_univ (idx t).support)]
  rfl

private lemma G_top (S : Finset F) (t : Fin n → ℕ) (ht : ∑ i, t i = S.card) :
    (∏ i, ((t i).factorial : F)) * (G S n).coeff (idx t) = S.card.factorial := by
  classical
  let g : Polynomial F := ∏ c ∈ S, (Polynomial.X - Polynomial.C c)
  have hm : g.Monic := Polynomial.monic_prod_X_sub_C id S
  have hd : g.natDegree = S.card := Polynomial.natDegree_finsetProd_X_sub_C_eq_card S id
  have eg : G S n = g.eval₂ C (L F n) := by
    simp [g, G, Polynomial.eval₂_finsetProd]
  rw [eg, Polynomial.eval₂_eq_sum_range, hd, coeff_sum, sum_range_succ]
  have lo : ∀ j ∈ range S.card, coeff (idx t) (C (g.coeff j) * L F n ^ j) = 0 := by
    intro j hj
    rw [coeff_C_mul, coeff_eq_zero_of_totalDegree_lt, mul_zero]
    change _ < (idx t).degree
    rw [Finsupp.degree_eq_sum]; change _ < ∑ i, t i
    rw [ht]
    exact (totalDegree_pow ..).trans_lt ((Nat.mul_le_mul_left j Ldeg).trans_lt (by simpa using mem_range.mp hj))
  rw [sum_eq_zero lo, zero_add, coeff_C_mul, ← hd, hm.coeff_natDegree, one_mul, hd, pow_coeff t _ ht]
  have H := congrArg (fun a : ℕ => (a : F)) ((Nat.multinomial_spec univ t).trans (congrArg Nat.factorial ht))
  simpa only [Nat.cast_mul, Nat.cast_prod] using H

private lemma shift (S : Finset F) (t e : Fin n → ℕ) (c : F)
    (ht : ∑ i, t i = (∑ i, e i) + S.card) :
    (∏ i, ((t i).factorial : F)) * coeff (idx t) (monomial (idx e) c * G S n) =
    (S.card.factorial : F) * c * ∏ i, ((t i).descFactorial (e i) : F) := by
  classical
  rw [coeff_monomial_mul']
  by_cases h : ∀ i, e i ≤ t i
  · rw [if_pos (show idx e ≤ idx t from h)]
    let b := fun i => t i - e i
    have hs : ∑ i, b i = S.card := by
      unfold b; rw [sum_tsub_distrib _ (fun i _ => h i)]; omega
    have fact : (∏ i, ((t i).factorial : F)) =
        (∏ i, ((b i).factorial : F)) * ∏ i, ((t i).descFactorial (e i) : F) := by
      rw [← prod_mul_distrib]; apply prod_congr rfl; intro i _
      simpa only [Nat.cast_mul] using congrArg (fun a : ℕ => (a : F)) (Nat.factorial_mul_descFactorial (h i)).symm
    have eb : idx t - idx e = idx b := by ext i; rfl
    rw [eb, fact, ← G_top S b hs]; ring
  · obtain ⟨i,hi⟩ := not_forall.mp h
    have hz := Nat.descFactorial_of_lt (Nat.lt_of_not_ge hi)
    rw [if_neg (show ¬ idx e ≤ idx t from h), mul_zero,
      prod_eq_zero (mem_univ i) (by rw [hz,Nat.cast_zero]), mul_zero]

private lemma mono_prod (u : Fin n → F) (e : Fin n → ℕ) :
    (∏ i, ((C (u i) * X i : P F n) ^ e i)) = monomial (idx e) (∏ i, u i ^ e i) := by
  simp_rw [mul_pow, ← map_pow]; rw [prod_mul_distrib, ← map_prod, prod_X_pow]
  rw [C_mul_monomial, mul_one]
  apply congrArg (fun k => monomial k (∏ i, u i ^ e i))
  ext i; simp [idx]

/-- Denominator-cleared falling-factorial identity (Sun–Zhao, §2). -/
theorem scaled_coeff (S : Finset F) (u : Fin n → F) (t : Fin n → ℕ)
    (ht : ∑ i, t i = (∑ j : Fin n, j.val) + S.card) :
    (∏ i, ((t i).factorial : F)) * coeff (idx t) (V u * G S n) =
      (S.card.factorial : F) * (fallMatrix u t).det := by
  classical
  rw [V, fallMatrix, Matrix.det_apply', Matrix.det_apply', sum_mul, coeff_sum, mul_sum, mul_sum]
  apply sum_congr rfl; intro σ _
  simp only [Matrix.of_apply]
  rw [mul_assoc, ← map_intCast (C : F →+* P F n), coeff_C_mul, mono_prod]
  have h := shift S t (fun i => (σ i).val) (∏ i, u i ^ (σ i).val)
    (by rwa [Equiv.sum_comp σ (fun i => i.val)])
  rw [prod_mul_distrib]; linear_combination (Equiv.Perm.sign σ : ℤ) * h

private lemma Vdeg (u : Fin n → F) : (V u).totalDegree ≤ ∑ j : Fin n, j.val := by
  classical
  rw [V, Matrix.det_apply]
  apply totalDegree_finsetSum_le; intro σ _
  apply (totalDegree_smul_le ..).trans ((totalDegree_finsetProd ..).trans ?_)
  rw [← Equiv.sum_comp σ (fun i : Fin n => i.val)]
  apply sum_le_sum; intro i _
  exact (totalDegree_pow ..).trans ((Nat.mul_le_mul_left _ ((totalDegree_mul ..).trans (by simp : _ ≤ 1))).trans_eq (Nat.mul_one _))

/-- General-arity grid obstruction: an invertible falling-factorial matrix is
incompatible with a cover of all restricted sums having the specified cardinality. -/
theorem matrix_obstruction (A : Finset F) (w : Fin n → F) (hw : ∀ i, w i ≠ 0)
    (t : Fin n → ℕ) (htA : ∀ i, t i < A.card)
    (ht : ∑ i, t i = (∑ j : Fin n, j.val) + (sums A w).card)
    (hf : (((sums A w).card.factorial : ℕ) : F) ≠ 0) :
    (fallMatrix (fun i => (w i)⁻¹) t).det = 0 := by
  classical
  let S := sums A w
  let u := fun i => (w i)⁻¹
  let P₀ := V u * G S n
  by_contra hn
  have hc : coeff (idx t) P₀ ≠ 0 := by
    intro hc
    have E := scaled_coeff S u t ht
    change _ * coeff (idx t) P₀ = _ at E
    rw [hc,mul_zero] at E
    exact mul_ne_zero hf hn E.symm
  have hd : P₀.totalDegree = (idx t).degree := by
    apply le_antisymm _ (le_totalDegree (mem_support_iff.mpr hc))
    change P₀.totalDegree ≤ (idx t).degree
    rw [Finsupp.degree_eq_sum]; change _ ≤ ∑ i, t i
    rw [ht]; exact (totalDegree_mul ..).trans (Nat.add_le_add (Vdeg u) (Gdeg S))
  let grid := fun i => A.image (w i * ·)
  obtain ⟨x,hx,hxne⟩ := combinatorial_nullstellensatz_exists_eval_nonzero _ _ hc hd grid
    (fun i => by simpa [idx,grid,Finset.card_image_of_injective _ (mul_right_injective₀ (hw i))] using htA i)
  choose v hv hxeq using fun i => mem_image.mp (hx i)
  have huv (i) : u i * x i = v i := by rw [← hxeq i]; simp [u, hw i]
  by_cases hinj : Function.Injective v
  · let e : Fin n ↪ A := ⟨fun i => ⟨v i,hv i⟩, fun _ _ he => hinj (congrArg Subtype.val he)⟩
    have hS : (∑ i, x i) ∈ S := mem_sums.mpr ⟨e,sum_congr rfl (fun i _ => hxeq i)⟩
    have hz : eval x (G S n) = 0 := by
      simp only [G, L, map_prod, map_sub, map_sum, eval_X, eval_C]
      exact prod_eq_zero hS (sub_self _)
    exact hxne (by simp [P₀,hz])
  · obtain ⟨i,j,he,hij⟩ := Function.not_injective_iff.mp hinj
    have hz : eval x (V u) = 0 := by
      rw [V,RingHom.map_det]; apply Matrix.det_zero_of_column_eq hij; intro k
      simp [RingHom.mapMatrix_apply,huv,he]
    exact hxne (by simp [P₀,hz])

private def cubic (a b c x y z : F) :=
  (b*y-a*x)*(c^2*z*(z-1)-a^2*x*(x-1)) -
    (c*z-a*x)*(b^2*y*(y-1)-a^2*x*(x-1))

private lemma det_three (u : Fin 3 → F) (x y z : ℕ) :
    (fallMatrix u ![x,y,z]).det = cubic (u 0) (u 1) (u 2) x y z := by
  have row2 (t : Fin 3 → ℕ) (i : Fin 3) : fallMatrix u t 2 i =
      (t i : F) * ((t i : F)-1) * u i ^ 2 := by
    change ((t i).descFactorial 2 : F) * u i ^ (2:ℕ) = _
    rw [Nat.cast_descFactorial_two]
  rw [Matrix.det_fin_three]; simp only [row2]; simp [fallMatrix, cubic]; ring

/-- The third forward difference on the plane `x+y+z = constant`. -/
private lemma third_diff (a b c x y z : F) :
    cubic a b c x (y+3) z - 3*cubic a b c x (y+2) (z+1) +
    3*cubic a b c x (y+1) (z+2) - cubic a b c x y (z+3) = 6*b*c*(b+c) := by
  unfold cubic; ring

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

/-- A reusable cardinality bound at any arity. It suffices to exhibit, at each
putative smaller output cardinality, one admissible exponent vector with nonzero determinant. -/
theorem card_ge_of_matrix_witness (A : Finset F) (w : Fin n → F) (hw : ∀ i, w i ≠ 0)
    (k : ℕ) (hp : ringChar F = 0 ∨ k ≤ ringChar F)
    (H : ∀ d < k, ∃ t : Fin n → ℕ, (∀ i, t i < A.card) ∧
      (∑ i, t i) = (∑ j : Fin n, j.val) + d ∧
      (fallMatrix (fun i => (w i)⁻¹) t).det ≠ 0) : k ≤ (sums A w).card := by
  by_contra! hd
  obtain ⟨t,ht,hs,hn⟩ := H _ hd
  exact hn (matrix_obstruction A w hw t ht hs (factorial_nonzero _ (by omega)))

private lemma large_char (A : Finset F) (w : Fin 3 → F) (hw : ∀ i, w i ≠ 0)
    (hm : 4 ≤ A.card) (hp : (6:F) ≠ 0) (hgood : w 1 + w 2 ≠ 0) : Bound A w := by
  classical
  let m := A.card
  let d := (sums A w).card
  let u := fun i => (w i)⁻¹
  have hu : u 1 + u 2 ≠ 0 := by
    dsimp [u]; intro H; apply hgood
    field_simp [hw] at H; linear_combination H
  by_contra hbad
  have hb : (d:ℤ) < lower A w := lt_of_not_ge hbad
  have h1 := lower_le_size A w
  have hs : d ≤ 3*m-9 := by dsimp [m]; norm_num at h1; omega
  have hf : (d.factorial : F) ≠ 0 := by
    apply factorial_nonzero
    by_cases h : ringChar F = 0
    · exact Or.inl h
    · have h2 := lower_le_char A w h
      have hpen : penalty w = 0 := by simp [penalty]
      rw [hpen,sub_zero] at h2
      exact Or.inr (by omega)
  let y := min d (m-4)
  let z := min (d-y) (m-4)
  let x := d-y-z
  have hm' : 4 ≤ m := hm
  have hx : x < m := by dsimp [x,z,y]; omega
  have hy : y ≤ m-4 := min_le_right ..
  have hz : z ≤ m-4 := min_le_right ..
  have hxyz : x+y+z = d := by dsimp [x,y,z]; omega
  have zeroAt (r s : ℕ) (hrs : r+s=3) : cubic (u 0) (u 1) (u 2) x ((y+r : ℕ) : F) ((z+s : ℕ) : F) = 0 := by
    rw [← det_three u]
    apply matrix_obstruction A w hw
    · intro i; fin_cases i <;> simp <;> omega
    · rw [Fin.sum_univ_three,Fin.sum_univ_three]; change x + (y+r) + (z+s) = 0+1+2+d
      omega
    · exact hf
  have h0 := zeroAt 0 3 rfl
  have h1' := zeroAt 1 2 rfl
  have h2' := zeroAt 2 1 rfl
  have h3 := zeroAt 3 0 rfl
  push_cast at h0 h1' h2' h3
  simp only [add_zero] at h0 h3
  have H := third_diff (u 0) (u 1) (u 2) x y z
  rw [h3,h2',h1',h0] at H
  apply (mul_ne_zero (mul_ne_zero (mul_ne_zero hp (inv_ne_zero (hw 1))) (inv_ne_zero (hw 2))) hu)
  change 6 * u 1 * u 2 * (u 1 + u 2) = 0
  simpa only [mul_zero,sub_zero,add_zero] using H.symm

private lemma sums_reorder_subset (A : Finset F) (w : Fin n → F) (σ : Equiv.Perm (Fin n)) :
    sums A (w ∘ σ) ⊆ sums A w := by
  classical
  intro z hz
  obtain ⟨e,rfl⟩ := mem_sums.mp hz
  refine mem_sums.mpr ⟨σ.symm.toEmbedding.trans e, ?_⟩
  symm
  simpa using (Equiv.sum_comp σ (fun i => w i * (e (σ.symm i) : F)))

private lemma ordered (A : Finset F) (w : Fin 3 → F) (hw : ∀ i, w i ≠ 0)
    (hm : 4 ≤ A.card) (h2 : (2:F) ≠ 0) (hgood : w 1+w 2 ≠ 0) : Bound A w := by
  classical
  by_cases h3 : (3:F)=0
  · have hc : ringChar F = 3 := CharP.ringChar_of_prime_eq_zero Nat.prime_three (by exact_mod_cast h3)
    obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0 < A.card by omega)
    let v : Fin 2 → F := fun i => w i.succ
    let B := A.erase x
    have hcard : B.card = A.card-1 := card_erase_of_mem hx
    have hn := Two.nonopposite B (hw 1) (hw 2) hgood
    have he : Two.sums B (w 1) (w 2) = sums B v := by
      ext z; rw [mem_sums]; exact Two.mem_sums_embedding B v z
    rw [he,hc] at hn
    have hfix := card_fix_first A w x hx
    change (sums B v).card ≤ _ at hfix
    have hl := lower_le_char A w (by omega)
    have hp : penalty w = 0 := by simp [penalty]
    rw [hp,sub_zero,hc] at hl
    norm_num at hn
    unfold Bound; omega
  · apply large_char A w hw hm _ hgood
    convert mul_ne_zero h2 h3 using 1; norm_num

end
end SunWeightedEH.Three

namespace SunWeightedEH
variable {F : Type*} [Field F]

/-- Full arity three over arbitrary fields; there is no restriction on the characteristic. -/
theorem bound_three (A : Finset F) (w : Fin 3 → F) (hw : ∀ i, w i ≠ 0) : Bound A w := by
  classical
  by_cases hm : A.card ≤ 3
  · exact bound_of_card_le_arity A w hm
  have hm' : 4 ≤ A.card := by omega
  by_cases h2 : (2:F)=0
  · have hc : ringChar F = 2 := CharP.ringChar_of_prime_eq_zero Nat.prime_two (by exact_mod_cast h2)
    apply bound_of_many_inputs A w hw <;> omega
  have perm (σ : Equiv.Perm (Fin 3)) (h : w (σ 1) + w (σ 2) ≠ 0) : Bound A w := by
    have ho := Three.ordered A (w ∘ σ) (fun i => hw _) hm' h2 h
    have hh := Finset.card_le_card (Three.sums_reorder_subset A w σ)
    have he : lower A (w ∘ σ) = lower A w := by simp [lower,penalty]
    unfold Bound at ho ⊢; rw [he] at ho; exact ho.trans (by exact_mod_cast hh)
  by_cases h12 : w 1 + w 2 ≠ 0
  · exact Three.ordered A w hw hm' h2 h12
  by_cases h02 : w 0 + w 2 ≠ 0
  · apply perm (Equiv.swap 0 1); simpa [Equiv.swap_apply_def] using h02
  apply perm (Equiv.swap 0 2)
  simp only [not_not] at h12 h02
  have heq : w 0 = w 1 := by linear_combination h02-h12
  have hn : w 1 + w 0 ≠ 0 := by rw [heq,← two_mul]; exact mul_ne_zero h2 (hw 1)
  simpa [Equiv.swap_apply_def] using hn

#print axioms Three.matrix_obstruction
#print axioms Three.card_ge_of_matrix_witness
#print axioms bound_three
end SunWeightedEH
