import Mathlib.Combinatorics.Nullstellensatz
import Mathlib.Algebra.MvPolynomial.Coeff
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Data.Nat.Factorial.NatCast
import Mathlib.Tactic.Ring

/-! # A coefficient test for weighted permutation sums

Section 3 of the local candidate proof of Sun–Zhao Conjecture 1.1
(arXiv:0810.0467). All identities take place in the given field.
-/

namespace SunWeightedEH.Coefficient
open Finset MvPolynomial
open scoped BigOperators
noncomputable section
variable {F : Type*} [Field F] {h : ℕ}

/-- Reverse the order of the columns of the usual Vandermonde, then transpose.
This changes its determinant by at most a sign. -/
def dualV (F : Type*) [Field F] (h : ℕ) : MvPolynomial (Fin h) F :=
  (Matrix.of fun j i : Fin h => (X i : MvPolynomial (Fin h) F) ^ j.rev.val).det

def lin (w : Fin h → F) : MvPolynomial (Fin h) F := ∑ i, w i • X i

def stair (h : ℕ) : ℕ := ∑ i : Fin h, i.val

theorem stair_eq_choose_two (h : ℕ) : stair h = h.choose 2 := by
  rw [stair, Fin.sum_univ_eq_sum_range (fun i => i), sum_range_id, Nat.choose_two_right]

private lemma lin_degree (w : Fin h → F) : (lin w).totalDegree ≤ 1 := by
  apply totalDegree_finsetSum_le
  intro i _
  exact (totalDegree_smul_le ..).trans (totalDegree_X i).le

private lemma dualV_degree : (dualV F h).totalDegree ≤ stair h := by
  classical
  unfold dualV
  rw [Matrix.det_apply]
  apply totalDegree_finsetSum_le
  intro σ _
  refine (totalDegree_smul_le ..).trans ((totalDegree_finsetProd ..).trans ?_)
  simp only [Matrix.of_apply, totalDegree_X_pow]
  change (∑ i, (Fin.revPerm (σ i)).val) ≤ _
  rw [Equiv.sum_comp σ (fun j : Fin h => (Fin.revPerm j).val),
      Equiv.sum_comp Fin.revPerm (fun j : Fin h => j.val)]
  rfl

private lemma dualV_zero {x : Fin h → F} (hx : ¬ Function.Injective x) :
    eval x (dualV F h) = 0 := by
  classical
  obtain ⟨i,j,hij,hne⟩ := Function.not_injective_iff.mp hx
  unfold dualV
  rw [RingHom.map_det]
  apply Matrix.det_zero_of_column_eq hne
  intro k
  simp [RingHom.mapMatrix_apply, hij]

/-- Grid form of the permutation coefficient test. `S` is any cover of all
weighted sums obtained by choosing distinct entries of `A`. -/
theorem card_gt_of_gridCoeff (A S : Finset F) (w : Fin h → F) (d : ℕ) (b : Fin h →₀ ℕ)
    (hb : ∀ i, b i < A.card) (hdeg : b.degree = stair h + d)
    (hc : coeff b (dualV F h * lin w ^ d) ≠ 0)
    (hcover : ∀ x : Fin h → F, (∀ i, x i ∈ A) → Function.Injective x → ∑ i, w i * x i ∈ S) :
    d < S.card := by
  classical
  by_contra! hS
  let g : Polynomial F := Polynomial.X ^ (d - S.card) * ∏ a ∈ S, (Polynomial.X - Polynomial.C a)
  have gm : g.Monic := (Polynomial.monic_X_pow _).mul (Polynomial.monic_prod_X_sub_C (fun a : F => a) S)
  have gd : g.natDegree = d := by
    unfold g
    rw [Polynomial.natDegree_mul (pow_ne_zero (d - S.card) (Polynomial.X_ne_zero (R := F)))
      ((Polynomial.monic_prod_X_sub_C (fun a : F => a) S).ne_zero), Polynomial.natDegree_X_pow,
      Polynomial.natDegree_finsetProd_X_sub_C_eq_card S (fun a : F => a), Nat.sub_add_cancel hS]
  let P := dualV F h * g.eval₂ C (lin w)
  have expand : P = ∑ j ∈ range (d+1), C (g.coeff j) * (dualV F h * lin w ^ j) := by
    simp only [P, Polynomial.eval₂_eq_sum_range, gd, mul_sum]
    apply sum_congr rfl; intro _ _; ring
  have degj (j : ℕ) : (dualV F h * lin w ^ j).totalDegree ≤ stair h + j := by
    refine (totalDegree_mul ..).trans (Nat.add_le_add dualV_degree ?_)
    exact (totalDegree_pow ..).trans ((Nat.mul_le_mul_left j (lin_degree w)).trans_eq (Nat.mul_one j))
  have hPb : coeff b P ≠ 0 := by
    rw [expand, coeff_sum, sum_range_succ]
    have low : ∀ j ∈ range d, coeff b (C (g.coeff j) * (dualV F h * lin w ^ j)) = 0 := by
      intro j hj
      rw [coeff_C_mul, coeff_eq_zero_of_totalDegree_lt, mul_zero]
      change _ < b.degree
      rw [hdeg]
      exact (degj j).trans_lt (Nat.add_lt_add_left (mem_range.mp hj) _)
    rw [sum_eq_zero low, zero_add, coeff_C_mul, ← gd, gm.coeff_natDegree, one_mul, gd]
    exact hc
  have hPd : P.totalDegree = b.degree := by
    apply le_antisymm _ (le_totalDegree (mem_support_iff.mpr hPb))
    change P.totalDegree ≤ b.degree
    rw [expand, hdeg]
    apply totalDegree_finsetSum_le
    intro j hj
    exact (totalDegree_mul ..).trans (by simpa using ((degj j).trans (Nat.add_le_add_left (Nat.le_of_lt_succ (mem_range.mp hj)) _)))
  obtain ⟨x,hx,hPx⟩ := combinatorial_nullstellensatz_exists_eval_nonzero P b hPb hPd (fun _ => A) hb
  apply hPx
  by_cases hi : Function.Injective x
  · have hsum := hcover x hx hi
    have hroot : (∏ a ∈ S, ((∑ i, w i * x i) - a)) = 0 :=
      prod_eq_zero hsum (sub_self _)
    simp [P, g, Polynomial.eval₂_mul, Polynomial.eval₂_finsetProd, lin, smul_eq_C_mul, hroot]
  · simp [P, dualV_zero hi]

def idx {ι : Type*} [Finite ι] (f : ι → ℕ) : ι →₀ ℕ := Finsupp.equivFunOnFinite.symm f

private lemma index_prod {R ι : Type*} [CommSemiring R] [Fintype ι] (j : ι → ℕ) :
    (∏ i, (X i : MvPolynomial ι R) ^ j i) = monomial (idx j) 1 := by
  classical
  rw [prod_X_pow]
  apply congrArg (fun e => monomial e (1 : R))
  ext i
  simp [idx]

private lemma coeff_translate_prod {R ι : Type*} [CommSemiring R] [Fintype ι]
    (u : ι → R) (j k : ι → ℕ) :
    coeff (idx k) (∏ i, (X i + C (u i) : MvPolynomial ι R) ^ j i) =
      ∏ i, ((j i).choose (k i) : R) * u i ^ (j i - k i) := by
  classical
  let f (i : ι) (e : ℕ) : R := (j i).choose e * u i ^ (j i - e)
  have row (i : ι) : (X i + C (u i) : MvPolynomial ι R) ^ j i =
      ∑ e ∈ range (j i + 1), C (f i e) * X i ^ e := by
    rw [add_pow]
    apply sum_congr rfl; intro e _
    simp [f, mul_comm, mul_left_comm]
  simp_rw [row]
  rw [prod_univ_sum, coeff_sum]
  have term (v : ι → ℕ) : coeff (idx k) (∏ i, C (f i (v i)) * X i ^ v i) =
      if v = k then ∏ i, f i (v i) else 0 := by
    rw [prod_mul_distrib, ← map_prod, index_prod, coeff_C_mul, coeff_monomial]
    simp [idx]
  simp_rw [term]
  rw [sum_ite_eq']
  split_ifs with hk
  · rfl
  · obtain ⟨i,hi⟩ : ∃ i, j i < k i := by
      simpa [Fintype.mem_piFinset, Nat.lt_succ_iff] using hk
    exact (prod_eq_zero (mem_univ i) (by rw [Nat.choose_eq_zero_of_lt hi]; simp)).symm

/-- `[X^k] det((X_i+u_i)^j)` as a binomial determinant. Transposing
both matrices fixes the row/column convention, without a sign factor. -/
theorem coeff_translate_det {R : Type*} [CommRing R] (u : Fin h → R) (k : Fin h → ℕ) :
    coeff (idx k) (Matrix.vandermonde (fun i => X i + C (u i))).det =
      (Matrix.of fun j i : Fin h => (j.val.choose (k i) : R) * u i ^ (j.val - k i)).det := by
  classical
  rw [← Matrix.det_transpose (Matrix.vandermonde _), Matrix.det_apply', Matrix.det_apply', coeff_sum]
  apply sum_congr rfl; intro σ _
  simp only [Matrix.transpose_apply, Matrix.vandermonde_apply, Matrix.of_apply]
  rw [← map_intCast (C : R →+* MvPolynomial (Fin h) R), coeff_C_mul, coeff_translate_prod]

private lemma factorial_identity {ι : Type*} [Fintype ι] (j k : ι → ℕ) (hk : ∀ i, k i ≤ j i) :
    Nat.multinomial univ (fun i => j i - k i) * (∏ i, (j i).factorial) =
      (∑ i, (j i - k i)).factorial * (∏ i, (k i).factorial) * ∏ i, (j i).choose (k i) := by
  have eqj (i : ι) := Nat.choose_mul_factorial_mul_factorial (hk i)
  simp_rw [← eqj, prod_mul_distrib]
  rw [← Nat.multinomial_spec univ (fun i => j i - k i)]
  ac_rfl

private lemma lin_index (w : Fin h → F) (v : Fin h → ℕ) (d : ℕ) (hv : ∑ i, v i = d) :
    coeff (idx v) (lin w ^ d) = (Nat.multinomial univ v : F) * ∏ i, w i ^ v i := by
  simp only [lin, coeff_linearCombination_X_pow_of_fintype]
  have hs : (idx v).sum (fun _ m => m) = d := by
    rw [Finsupp.sum_fintype]; exact hv; simp
  rw [if_pos hs, ← Finsupp.multinomial_of_support_subset (subset_univ (idx v).support),
      Finsupp.prod_fintype _ _ (by simp)]
  rfl

private lemma compatible_sum (k : Fin h → Fin h) (σ : Equiv.Perm (Fin h)) (d : ℕ)
    (hs : (∑ i, (k i).val) + d = stair h) (hj : ∀ i, k i ≤ σ i) :
    (∑ i, ((σ i).val - (k i).val)) = d := by
  have H : ∀ i ∈ (univ : Finset (Fin h)), (k i).val ≤ (σ i).val := fun i _ => hj i
  rw [sum_tsub_distrib _ H, Equiv.sum_comp σ (fun i => i.val)]
  change stair h - _ = d
  omega

private lemma grid_term (w : Fin h → F) (k : Fin h → Fin h) (d : ℕ)
    (hs : (∑ i, (k i).val) + d = stair h) (σ : Equiv.Perm (Fin h)) :
    coeff (idx (fun i => (k i).rev.val))
        ((∏ i, (X i : MvPolynomial (Fin h) F) ^ (σ i).rev.val) * lin w ^ d) *
      (∏ j : Fin h, (j.val.factorial : F)) =
    ((d.factorial : F) * ∏ i, ((k i).val.factorial : F)) *
      ∏ i, ((σ i).val.choose (k i).val : F) * w i ^ ((σ i).val - (k i).val) := by
  classical
  rw [index_prod, coeff_monomial_mul']
  by_cases hj : ∀ i, k i ≤ σ i
  · have hle : idx (fun i => (σ i).rev.val) ≤ idx (fun i => (k i).rev.val) :=
      fun i => by change (σ i).rev ≤ (k i).rev; simpa using hj i
    rw [if_pos hle, one_mul]
    let v (i : Fin h) := (σ i).val - (k i).val
    have he : idx (fun i => (k i).rev.val) - idx (fun i => (σ i).rev.val) = idx v := by
      ext i
      change (k i).rev.val - (σ i).rev.val = (σ i).val - (k i).val
      simp only [Fin.val_rev]; have := (k i).isLt; have := (σ i).isLt; omega
    have hv := compatible_sum k σ d hs hj
    rw [he, lin_index w v d hv, prod_mul_distrib]
    have H := factorial_identity (fun i => (σ i).val) (fun i => (k i).val) hj
    rw [hv, Equiv.prod_comp σ (fun i => i.val.factorial)] at H
    have HF := congrArg (fun m : ℕ => (m : F)) H
    push_cast at HF
    change (Nat.multinomial univ v : F) * _ * _ = _
    calc
      _ = ((Nat.multinomial univ v : F) * ∏ j : Fin h, (j.val.factorial : F)) * ∏ i, w i ^ v i := by ring
      _ = _ := by rw [show ((Nat.multinomial univ v : F) * ∏ j : Fin h, (j.val.factorial : F)) = _ from HF]; ring
  · obtain ⟨i,hi⟩ : ∃ i, σ i < k i := by simpa using hj
    have hn : ¬ idx (fun i => (σ i).rev.val) ≤ idx (fun i => (k i).rev.val) := by
      intro H
      have Q : (σ i).rev ≤ (k i).rev := H i
      exact (not_le.mpr hi) (by simpa using Q)
    have hz : (∏ l, ((σ l).val.choose (k l).val : F) * w l ^ ((σ l).val - (k l).val)) = 0 :=
      prod_eq_zero (mem_univ i) (by rw [Nat.choose_eq_zero_of_lt (show (σ i).val < (k i).val from hi)]; simp)
    rw [if_neg hn, zero_mul, hz, mul_zero]

/-- The factorial bridge, with all denominators cleared. No `stair h` factorial occurs. -/
theorem gridCoeff_mul_factorials (w : Fin h → F) (k : Fin h → Fin h) (d : ℕ)
    (hs : (∑ i, (k i).val) + d = stair h) :
    coeff (idx (fun i => (k i).rev.val)) (dualV F h * lin w ^ d) * (∏ j : Fin h, (j.val.factorial : F)) =
      ((d.factorial : F) * ∏ i, ((k i).val.factorial : F)) *
        coeff (idx (fun i => (k i).val)) (Matrix.vandermonde (fun i => X i + C (w i))).det := by
  classical
  rw [coeff_translate_det, dualV, Matrix.det_apply', Matrix.det_apply', sum_mul, coeff_sum, sum_mul, mul_sum]
  apply sum_congr rfl; intro σ _
  simp only [Matrix.of_apply]
  rw [mul_assoc, ← map_intCast (C : F →+* MvPolynomial (Fin h) F), coeff_C_mul]
  rw [mul_assoc, grid_term w k d hs σ]
  ring

private lemma rev_degree (k : Fin h → Fin h) (d : ℕ) (hs : (∑ i, (k i).val) + d = stair h) :
    (idx (fun i => (k i).rev.val)).degree = stair h + d := by
  have both (f : Fin h → Fin h) : (∑ i, (f i).rev.val) + (∑ i, (f i).val) = ∑ _ : Fin h, (h - 1) := by
    rw [← sum_add_distrib]; apply sum_congr rfl; intro i _
    simp only [Fin.val_rev]; have := (f i).isLt; omega
  have ha := both k
  have hi := both id
  change (∑ i : Fin h, (Fin.revPerm i).val) + stair h = _ at hi
  rw [Equiv.sum_comp Fin.revPerm (fun i : Fin h => i.val)] at hi
  change stair h + stair h = _ at hi
  rw [Finsupp.degree_eq_sum]
  change (∑ i, (k i).rev.val) = _
  omega

/-- A nonzero coefficient in the component of degree `stair h - d` implies
at least `d + 1` distinct outputs on every grid of at least `h` inputs. -/
theorem card_gt_of_translateCoeff (A S : Finset F) (w : Fin h → F) (k : Fin h → Fin h) (d : ℕ)
    (hA : h ≤ A.card) (hs : (∑ i, (k i).val) + d = stair h)
    (hdf : (d.factorial : F) ≠ 0) (hkf : ∀ i, ((k i).val.factorial : F) ≠ 0)
    (hc : coeff (idx (fun i => (k i).val)) (Matrix.vandermonde (fun i => X i + C (w i))).det ≠ 0)
    (hcover : ∀ x : Fin h → F, (∀ i, x i ∈ A) → Function.Injective x → ∑ i, w i * x i ∈ S) :
    d < S.card := by
  classical
  apply card_gt_of_gridCoeff A S w d _ (fun i => (k i).rev.isLt.trans_le hA) (rev_degree k d hs) _ hcover
  intro H
  have bad := gridCoeff_mul_factorials w k d hs
  rw [H, zero_mul] at bad
  exact mul_ne_zero (mul_ne_zero hdf (prod_ne_zero_iff.mpr fun i _ => hkf i)) hc bad.symm

/-- A nonzero monomial in a translated Vandermonde uses exponent < `h` in
*each* variable. There is no assumption on the field characteristic. -/
theorem exponents_lt_of_translateCoeff {R : Type*} [CommRing R] (u : Fin h → R) (e : Fin h →₀ ℕ)
    (hc : coeff e (Matrix.vandermonde (fun i => X i + C (u i))).det ≠ 0) (i : Fin h) : e i < h := by
  classical
  have eqe : idx (fun i => e i) = e := Finsupp.equivFunOnFinite_symm_coe _
  rw [← eqe] at hc
  rw [coeff_translate_det, Matrix.det_apply'] at hc
  obtain ⟨σ, -, hv⟩ := exists_ne_zero_of_sum_ne_zero hc
  by_contra! hi
  apply hv
  apply mul_eq_zero_of_right
  apply prod_eq_zero (mem_univ i)
  change (((σ i).val.choose (e i) : ℕ) : R) * _ = 0
  rw [Nat.choose_eq_zero_of_lt ((σ i).isLt.trans_le hi), Nat.cast_zero, zero_mul]

private lemma fact_nz (r : ℕ) (hr : ringChar F = 0 ∨ r < ringChar F) : (r.factorial : F) ≠ 0 := by
  rcases hr with hc | hp
  · let : CharZero F := (CharP.ringChar_zero_iff_CharZero F).mp hc
    exact Nat.cast_ne_zero.mpr r.factorial_ne_zero
  · let : Fact (ringChar F).Prime := ⟨(CharP.char_is_prime_or_zero F (ringChar F)).resolve_right (by omega)⟩
    exact ((IsUnit.natCast_factorial_iff_of_charP (A := F) (ringChar F)).mpr hp).ne_zero

/-- Interface for a single monomial of `V(X+w)` on an arbitrary field. `e`
is an ordinary multi-index; the individual exponent bounds are derived. -/
theorem card_gt_of_coeff (A S : Finset F) (w : Fin h → F) (e : Fin h →₀ ℕ) (d : ℕ)
    (hA : h ≤ A.card) (hs : e.degree + d = stair h)
    (hchar : ringChar F = 0 ∨ (d < ringChar F ∧ h ≤ ringChar F))
    (hc : coeff e (Matrix.vandermonde (fun i => X i + C (w i))).det ≠ 0)
    (hcover : ∀ x : Fin h → F, (∀ i, x i ∈ A) → Function.Injective x → ∑ i, w i * x i ∈ S) :
    d < S.card := by
  let k (i : Fin h) : Fin h := ⟨e i, exponents_lt_of_translateCoeff w e hc i⟩
  have he : idx (fun i => (k i).val) = e := Finsupp.equivFunOnFinite_symm_coe _
  apply card_gt_of_translateCoeff A S w k d hA (by simpa only [Finsupp.degree_eq_sum] using hs)
    (fact_nz _ (hchar.imp_right And.left)) (fun i => fact_nz _ (hchar.imp_right (fun H => (k i).isLt.trans_le H.2)))
    (by rwa [he]) hcover

/-- Homogeneous-component interface: no monomial or individual exponent bounds
need be provided by a caller. -/
theorem card_gt_of_component (A S : Finset F) (w : Fin h → F) (s d : ℕ)
    (hA : h ≤ A.card) (hs : s + d = stair h)
    (hchar : ringChar F = 0 ∨ (d < ringChar F ∧ h ≤ ringChar F))
    (hc : homogeneousComponent s (Matrix.vandermonde (fun i => X i + C (w i))).det ≠ 0)
    (hcover : ∀ x : Fin h → F, (∀ i, x i ∈ A) → Function.Injective x → ∑ i, w i * x i ∈ S) :
    d < S.card := by
  obtain ⟨e,he⟩ := exists_coeff_ne_zero hc
  rw [coeff_homogeneousComponent] at he
  by_cases heq : e.degree = s
  · exact card_gt_of_coeff A S w e d hA (heq ▸ hs) hchar (by simpa only [if_pos heq] using he) hcover
  · simp [heq] at he

/-- The exact output set for the `h` slots on labelled pairwise distinct inputs `y`. -/
def permOutputs (w y : Fin h → F) : Finset F := by
  classical
  exact univ.image (fun σ : Equiv.Perm (Fin h) => ∑ i, w i * y (σ i))

private lemma permOutputs_cover (w y : Fin h → F)
    (x : Fin h → F) (hx : ∀ i, ∃ j, y j = x i) (hi : Function.Injective x) :
    ∑ i, w i * x i ∈ permOutputs w y := by
  classical
  choose f hf using hx
  have fi : Function.Injective f := fun i j hij => hi ((hf i).symm.trans ((congrArg y hij).trans (hf j)))
  let σ := Equiv.ofBijective f ⟨fi, Finite.surjective_of_injective fi⟩
  unfold permOutputs; apply Finset.mem_image.mpr; exact ⟨σ, mem_univ _, sum_congr rfl (fun i _ => congrArg (w i * ·) (hf i))⟩

/-- Permutation-output version of the homogeneous-component criterion. -/
theorem card_permOutputs_of_component (w y : Fin h → F) (hy : Function.Injective y) (s d : ℕ)
    (hs : s + d = stair h) (hchar : ringChar F = 0 ∨ (d < ringChar F ∧ h ≤ ringChar F))
    (hc : homogeneousComponent s (Matrix.vandermonde (fun i => X i + C (w i))).det ≠ 0) :
    d + 1 ≤ (permOutputs w y).card := by
  classical
  exact card_gt_of_component (univ.image y) (permOutputs w y) w s d
    (by simp [card_image_of_injective _ hy]) hs hchar hc (fun x hx hi => permOutputs_cover w y x (fun i => by simpa using hx i) hi)

/-- The literal polynomial in `z` whose coefficients are polynomials in `X`. -/
def pencil (w : Fin h → F) : Polynomial (MvPolynomial (Fin h) F) :=
  (Matrix.vandermonde (fun i => Polynomial.C (X i) + Polynomial.C (C (w i)) * Polynomial.X)).det

private def pencilMv (w : Fin h → F) : MvPolynomial (Option (Fin h)) F :=
  (Matrix.vandermonde (fun i => X (some i) + C (w i) * X none)).det

private lemma pencil_opt (w : Fin h → F) : optionEquivLeft F (Fin h) (pencilMv w) = pencil w := by
  simp [pencilMv, pencil, Matrix.det_vandermonde, optionEquivLeft_X_none]

private lemma pencil_homogeneous (w : Fin h → F) : (pencilMv w).IsHomogeneous (stair h) := by
  classical
  rw [pencilMv, Matrix.det_apply']
  apply IsHomogeneous.sum
  intro σ _
  rw [← map_intCast (C : F →+* MvPolynomial (Option (Fin h)) F)]
  apply IsHomogeneous.C_mul
  apply IsHomogeneous.prod
  intro j _
  simpa only [one_mul, Matrix.vandermonde_apply] using
    ((isHomogeneous_X F (some (σ j))).add (isHomogeneous_C_mul_X (w (σ j)) none)).pow j.val

/-- A mixed coefficient of the pencil determines its total degree exactly. -/
theorem pencil_bidegree (w : Fin h → F) (e : Fin h →₀ ℕ) (d : ℕ)
    (hne : coeff e ((pencil w).coeff d) ≠ 0) : e.degree + d = stair h := by
  rw [← pencil_opt, optionEquivLeft_coeff_coeff] at hne
  have H : (e.optionElim d).degree = stair h :=
    by_contra fun he => hne ((pencil_homogeneous w).coeff_eq_zero he)
  simpa [Finsupp.degree_eq_sum, Fintype.sum_option, add_comm] using H

private lemma pencil_eval_one (w : Fin h → F) : (pencil w).eval 1 =
    (Matrix.vandermonde (fun i => X i + C (w i))).det := by
  simp [pencil, Matrix.det_vandermonde, Polynomial.eval_prod]

/-- At a multi-index of complementary degree, setting `z = 1` preserves
exactly the specified `z` coefficient; no other powers contribute. -/
theorem coeff_pencil_at_complement (w : Fin h → F) (e : Fin h →₀ ℕ) (d : ℕ)
    (hs : e.degree + d = stair h) :
    coeff e (Matrix.vandermonde (fun i => X i + C (w i))).det = coeff e ((pencil w).coeff d) := by
  classical
  rw [← pencil_eval_one, Polynomial.eval_eq_sum_range, coeff_sum]
  simp only [one_pow, mul_one]
  apply sum_eq_single d
  · intro j _ hne
    by_contra hj
    exact hne (by have H := pencil_bidegree w e j hj; omega)
  · intro hd
    have hlt : (pencil w).natDegree < d := by simpa [Nat.lt_succ_iff] using hd
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt hlt, coeff_zero]

/-- The complementary homogeneous component of `V(X+w)` is exactly `[z^d]V(X+zw)`. -/
theorem component_eq_zCoeff (w : Fin h → F) (s d : ℕ) (hs : s + d = stair h) :
    homogeneousComponent s (Matrix.vandermonde (fun i => X i + C (w i))).det = (pencil w).coeff d := by
  classical
  ext e
  rw [coeff_homogeneousComponent]
  split_ifs with heq
  · exact coeff_pencil_at_complement w e d (heq ▸ hs)
  · symm
    by_contra he
    have H := pencil_bidegree w e d he
    omega

/-- The first implication of §3, with the hypothesis literally `[z^d] V(X+zw) ≠ 0`. -/
theorem card_permOutputs_of_zCoeff (w y : Fin h → F) (hy : Function.Injective y) (d : ℕ)
    (hchar : ringChar F = 0 ∨ (d < ringChar F ∧ h ≤ ringChar F))
    (hc : (pencil w).coeff d ≠ 0) : d + 1 ≤ (permOutputs w y).card := by
  obtain ⟨e,he⟩ := exists_coeff_ne_zero hc
  have hs := pencil_bidegree w e d he
  exact card_permOutputs_of_component w y hy e.degree d hs hchar ((component_eq_zCoeff w e.degree d hs).symm ▸ hc)

#print axioms card_permOutputs_of_zCoeff
#print axioms component_eq_zCoeff
#print axioms card_permOutputs_of_component
#print axioms exponents_lt_of_translateCoeff
#print axioms gridCoeff_mul_factorials
#print axioms card_gt_of_coeff
#print axioms card_gt_of_gridCoeff
end
end SunWeightedEH.Coefficient
