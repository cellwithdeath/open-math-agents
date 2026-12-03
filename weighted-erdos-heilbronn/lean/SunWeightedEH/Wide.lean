import SunWeightedEH.Three
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-! # The wide equal-grid branch of Sun–Zhao, Theorem 1.2 (arXiv:0810.0467)

We interpolate a determinant on a fixed-sum line in the last two exponent coordinates.
The preceding nonsingular minor is removed by a Schur complement.
-/
namespace SunWeightedEH.Wide
open Finset Polynomial Three
open scoped BigOperators
noncomputable section
variable {F : Type*} [Field F]

private def col (u b s : F) : ℕ → Polynomial F
  | 0 => 1
  | j+1 => col u b s j * (C (u*(b-j)) + C (u*s)*X)

private lemma col_top (u b s : F) (j : ℕ) : (col u b s j).natDegree ≤ j ∧
    (col u b s j).coeff j = (u*s)^j := by
  induction j with
  | zero => simp [col]
  | succ j ih =>
    have lin : (C (u*(b-j)) + C (u*s)*X).natDegree ≤ 1 := by
      exact natDegree_add_le_of_degree_le (by rw [natDegree_C]; decide) ((natDegree_C_mul_le ..).trans_eq natDegree_X)
    constructor
    · exact natDegree_mul_le.trans (Nat.add_le_add ih.1 lin)
    · rw [col, coeff_mul_add_eq_of_natDegree_le ih.1 lin, ih.2, pow_succ]
      simp

private lemma eval_col (u b s z : F) (j : ℕ) : (col u b s j).eval z =
    (descPochhammer F j).eval (b+s*z) * u^j := by
  induction j with
  | zero => simp [col]
  | succ j ih => simp [col, ih, descPochhammer_succ_eval, pow_succ]; ring

private def schurCol {r : ℕ} (T : Fin r → F) (u b s : F) (j : ℕ) :=
  col u b s j - ∑ i, C (T i) * col u b s i.val

private lemma schur_top {r j : ℕ} (T : Fin r → F) (u b s : F) (hj : r ≤ j) :
    (schurCol T u b s j).natDegree ≤ j ∧ (schurCol T u b s j).coeff j = (u*s)^j := by
  have deg (i : Fin r) : (C (T i) * col u b s i.val).natDegree < j :=
    (natDegree_C_mul_le ..).trans_lt ((col_top u b s i.val).1.trans_lt (i.isLt.trans_le hj))
  constructor
  · exact (natDegree_sub_le_of_le (col_top u b s j).1 (natDegree_sum_le_of_forall_le _ _ fun i _ => (deg i).le)).trans (max_le le_rfl le_rfl)
  · simp only [schurCol, coeff_sub, finsetSum_coeff, sum_eq_zero (fun i _ => coeff_eq_zero_of_natDegree_lt (deg i)), sub_zero, (col_top u b s j).2]

private def gapPoly {r : ℕ} (T : Matrix (Fin 2) (Fin r) F) (a b x y : F) :=
  schurCol (T 0) a x 1 r * schurCol (T 1) b y (-1) (r+1) -
    schurCol (T 0) b y (-1) r * schurCol (T 1) a x 1 (r+1)

private lemma gap_degree {r : ℕ} (T : Matrix (Fin 2) (Fin r) F) (a b x y : F) :
    (gapPoly T a b x y).natDegree ≤ r+(r+1) := by
  apply (natDegree_sub_le ..).trans; apply max_le <;> apply natDegree_mul_le.trans <;>
    exact Nat.add_le_add (schur_top _ _ _ _ le_rfl).1 (schur_top _ _ _ _ (Nat.le_succ r)).1

private lemma gap_top {r : ℕ} (T : Matrix (Fin 2) (Fin r) F) (a b x y : F) :
    (gapPoly T a b x y).coeff (r+(r+1)) = -(a^r * (-b)^r * (a+b)) := by
  rw [gapPoly, coeff_sub, coeff_mul_add_eq_of_natDegree_le (schur_top _ _ _ _ le_rfl).1
      (schur_top _ _ _ _ (Nat.le_succ r)).1, coeff_mul_add_eq_of_natDegree_le
      (schur_top _ _ _ _ le_rfl).1 (schur_top _ _ _ _ (Nat.le_succ r)).1]
  simp only [(schur_top _ _ _ _ le_rfl).2, (schur_top _ _ _ _ (Nat.le_succ r)).2, mul_one, mul_neg_one, pow_succ]
  ring

private lemma pair_split {m L g : ℕ} (hL : L < m) (hg : g ≤ 2*(m-1-L)) :
    ∃ x y, x+y=g ∧ x+L<m ∧ y+L<m := by
  refine ⟨min g (m-1-L),g - min g (m-1-L),?_,?_,?_⟩ <;> omega

/-- Given a nonsingular minor, append two non-opposite labels while allowing
every gain `g` from zero up to the full available exponent-box capacity. -/
theorem extend_pair {r m g : ℕ} (u : Fin r → F) (t : Fin r → ℕ) (H : (fallMatrix u t).det ≠ 0)
    (a b : F) (ha : a ≠ 0) (hb : b ≠ 0) (hp : a+b ≠ 0)
    (hc : 2*r+1 < ringChar F) (hm : 2*r+1 < m) (hg : g ≤ 2*(m-1-(2*r+1))) :
    ∃ l k : ℕ, l < m ∧ k < m ∧ l+k = (2*r+1)+g ∧
      (fallMatrix (Fin.append u ![a,b]) (Fin.append t ![l,k])).det ≠ 0 := by
  classical
  let L := 2*r+1
  have hL : L = 2*r+1 := rfl
  obtain ⟨x,y,hxy,hx,hy⟩ := pair_split hm hg
  let A := fallMatrix u t
  let : Invertible A := A.invertibleOfIsUnitDet (isUnit_iff_ne_zero.mpr H)
  let N : Matrix (Fin 2) (Fin r) F := Matrix.of fun j i => ((t i).descFactorial (r+j.val) : F) * u i^(r+j.val)
  let T := N * ⅟A
  let Q := gapPoly T a b x (y+L)
  have Qne : Q ≠ 0 := by
    intro eq
    have H' := gap_top T a b (x:F) (y+L)
    change Q.coeff _ = _ at H'
    rw [eq, coeff_zero] at H'
    exact (neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (pow_ne_zero _ ha) (pow_ne_zero _ (neg_ne_zero.mpr hb))) hp)) H'.symm
  have hsome : ∃ v : Fin (L+1), Q.eval (v.val : F) ≠ 0 := by
    by_contra! hh
    apply Qne
    have inj : Function.Injective (fun v : Fin (L+1) => (v.val : F)) := by
      intro i j eq
      exact Fin.ext (CharP.natCast_injOn_Iio F (ringChar F) ((Nat.le_of_lt_succ i.isLt).trans_lt hc)
        ((Nat.le_of_lt_succ j.isLt).trans_lt hc) eq)
    apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero Q inj hh
    rw [Fintype.card_fin]
    have hd := gap_degree T a b (x:F) (y+L)
    change Q.natDegree ≤ r+(r+1) at hd
    omega
  obtain ⟨v,hv⟩ := hsome
  let l := x+v.val
  let k := y+L-v.val
  have vv := v.isLt
  have hl : l < m := by dsimp [l]; omega
  have hk : k < m := by dsimp [k]; omega
  have hsum : l+k = 2*r+1+g := by dsimp [k,l]; omega
  refine ⟨l,k,hl,hk,hsum,?_⟩
  let U : Fin 2 → F := ![a,b]
  let E : Fin 2 → ℕ := ![l,k]
  let B : Matrix (Fin r) (Fin 2) F := Matrix.of fun j i => ((E i).descFactorial j.val : F) * U i ^ j.val
  let D : Matrix (Fin 2) (Fin 2) F := Matrix.of fun j i => ((E i).descFactorial (r+j.val) : F) * U i ^ (r+j.val)
  have heq : (fallMatrix (Fin.append u U) (Fin.append t E)).submatrix finSumFinEquiv finSumFinEquiv =
      Matrix.fromBlocks A B N D := by
    ext i j; cases i <;> cases j <;> simp [A,B,N,D,fallMatrix,Fin.append_left,Fin.append_right]
  rw [← Matrix.det_submatrix_equiv_self finSumFinEquiv, heq, Matrix.det_fromBlocks₁₁]
  apply mul_ne_zero H
  have hz₁ : (x:F) + 1*(v.val:F) = l := by simp [l]
  have hz₂ : (y:F) + (L:F) + (-1)*(v.val:F) = k := by
    change (y:F) + (L:F) + (-1)*(v.val:F) = ((y+L-v.val : ℕ) : F); rw [Nat.cast_sub (by omega : v.val ≤ y+L), Nat.cast_add y L]; ring
  have col₁ (j : ℕ) : (col a x 1 j).eval (v.val:F) = (l.descFactorial j : F) * a^j := by
    rw [eval_col, hz₁, descPochhammer_eval_eq_descFactorial]
  have col₂ (j : ℕ) : (col b (y+L) (-1) j).eval (v.val:F) = (k.descFactorial j : F) * b^j := by
    rw [eval_col, hz₂, descPochhammer_eval_eq_descFactorial]
  convert hv using 1
  rw [Matrix.det_fin_two]
  simp [Q, gapPoly, schurCol, Polynomial.eval_finsetSum, col₁, col₂, Matrix.mul_apply, B, D, T, E, U]

private def Witness {n : ℕ} (u : Fin n → F) (m d : ℕ) :=
  ∃ t : Fin n → ℕ, (∀ i, t i < m) ∧ (∑ i, t i) = (∑ j : Fin n, j.val) + d ∧ (fallMatrix u t).det ≠ 0

private lemma unperm {n m d : ℕ} (u : Fin n → F) (σ : Equiv.Perm (Fin n))
    (H : Witness (u ∘ σ) m d) : Witness u m d := by
  classical
  obtain ⟨t,ht,hs,hn⟩ := H
  let t' := t ∘ σ.symm
  refine ⟨t',fun i => ht _, (σ.symm.sum_comp t).trans hs, ?_⟩
  intro H'
  apply hn
  have e : (fallMatrix u t').submatrix id σ = fallMatrix (u ∘ σ) t := by
    ext j i; simp [fallMatrix, t']
  rw [← e, Matrix.det_permute', H', mul_zero]

private lemma good_tail {r : ℕ} (hr : 0 < r) (u : Fin (r+2) → F) (hu : ∀ i, u i ≠ 0) (h2 : (2:F) ≠ 0) :
    ∃ σ : Equiv.Perm (Fin (r+2)), u (σ (Fin.natAdd r 0)) + u (σ (Fin.natAdd r 1)) ≠ 0 := by
  let i : Fin (r+2) := 0
  let j := Fin.natAdd r (0:Fin 2)
  let k := Fin.natAdd r (1:Fin 2)
  have hij : i ≠ j := by intro e; have h := congrArg Fin.val e; simp [i,j] at h; omega
  have hik : i ≠ k := by intro e; have h := congrArg Fin.val e; simp [i,k] at h
  have hjk : j ≠ k := by simp [j,k]
  change ∃ σ : Equiv.Perm (Fin (r+2)), u (σ j) + u (σ k) ≠ 0
  by_cases hjk' : u j + u k ≠ 0
  · exact ⟨Equiv.refl _, hjk'⟩
  by_cases hik' : u i + u k ≠ 0
  · exact ⟨Equiv.swap i j, by simpa [Equiv.swap_apply_of_ne_of_ne hik.symm hjk.symm] using hik'⟩
  simp only [not_not] at hjk' hik'
  have hji : u j = u i := add_right_cancel (hjk'.trans hik'.symm)
  exact ⟨Equiv.swap i k, by simpa [Equiv.swap_apply_of_ne_of_ne hij.symm hjk, hji, ← two_mul] using mul_ne_zero h2 (hu i)⟩

private lemma base_two {m d : ℕ} (u : Fin 2 → F) (hu : ∀ i, u i ≠ 0)
    (hm : 2 ≤ m) (hd : d ≤ 2*(m-2)) (hp : d+1 < ringChar F) : Witness u m d := by
  obtain ⟨x,y,hxy,hx,hy⟩ := pair_split (m := m) (L := 1) (g := d) (by omega) (by simpa [Nat.sub_sub] using hd)
  have det (l k : ℕ) : (fallMatrix u ![l,k]).det = (k:F) * u 1 - (l:F)*u 0 := by
    simp [Matrix.det_fin_two, fallMatrix]
  by_cases h : (y:F)*u 1 - ((x+1:ℕ):F)*u 0 ≠ 0
  · exact ⟨![x+1,y],by intro i; fin_cases i <;> simp <;> omega, by simp [Fin.sum_univ_two]; omega,by rwa [det]⟩
  · refine ⟨![x,y+1],by intro i; fin_cases i <;> simp <;> omega, by simp [Fin.sum_univ_two]; omega,?_⟩
    rw [det]; intro H; simp only [not_not] at h; push_cast at H h
    have op : u 0 + u 1 = 0 := by linear_combination H-h
    have nz : ((d+1:ℕ):F) ≠ 0 := fun hz => hp.not_ge (Nat.le_of_dvd (by omega) ((ringChar.spec F _).mp hz))
    apply mul_ne_zero nz (hu 0)
    rw [← hxy]; push_cast; linear_combination (y:F) * op - h

private lemma add_two {r m d : ℕ} (u : Fin (r+2) → F) (hu : ∀ i, u i ≠ 0)
    (hd : d ≤ (r+2)*(m-(r+2))) (hm : 2*r+3 ≤ m) (hc : 2*r+1 < ringChar F)
    (hp : d < ringChar F) (hr : 0 < r)
    (ih : ∀ (u' : Fin r → F), (∀ i, u' i ≠ 0) → ∀ d' ≤ r*(m-r),
      d'+1 < ringChar F → Witness u' m d') : Witness u m d := by
  have h2 : (2:F) ≠ 0 := by
    intro hz; have h := (ringChar.spec F 2).mp (by exact_mod_cast hz)
    have := Nat.le_of_dvd (by decide : 0 < 2) h; omega
  obtain ⟨σ,hgood⟩ := good_tail hr u hu h2
  apply unperm u σ
  let v := u ∘ σ
  let f := fun i : Fin r => v (i.castAdd 2)
  let a := v (Fin.natAdd r 0)
  let b := v (Fin.natAdd r 1)
  let cap := 2*(m-1-(2*r+1))
  let d' := d - cap
  have identity : (r+2)*(m-(r+2)) = r*(m-r) + cap := by
    have h₁ : m-(r+2)+(r+2)=m := by omega
    have h₂ : m-r+r=m := by omega
    have h₃ : m-1-(2*r+1)+(2*r+2)=m := by omega
    dsimp [cap]; nlinarith [congrArg (r * ·) h₁,congrArg (r * ·) h₂]
  have hd' : d' ≤ r*(m-r) := by dsimp [d']; omega
  have hc' : d'+1 < ringChar F := by dsimp [d',cap]; omega
  obtain ⟨t, ht, hs, hn⟩ := ih f (fun i => hu _) d' hd' hc'
  obtain ⟨l,k,hl,hk,hg,hdet⟩ := extend_pair f t hn a b (hu _) (hu _) hgood hc (by omega : 2*r+1 < m) (min_le_right d cap)
  have hv : v = Fin.append f ![a,b] := by
    funext i; refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp [f,Fin.append_left]
    · fin_cases j <;> simp [a,b,Fin.append_right]
  refine ⟨Fin.append t ![l,k], ?_, ?_, ?_⟩
  · intro i; refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simpa [Fin.append_left] using ht j
    · fin_cases j <;> simpa [Fin.append_right] using ‹_›
  · rw [Fin.sum_univ_add,Fin.sum_univ_add]; simp only [Fin.append_left,Fin.append_right, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Fin.val_castAdd, Fin.val_natAdd, Fin.val_zero, Fin.val_one] 
    rw [hs]; dsimp [d'] at *; omega
  · change (fallMatrix v _).det ≠ 0; rwa [hv]

/-- All sizes below the cap have an admissible nonzero matrix witness. In the
recursive arity-two case only, we leave one additional unit below the characteristic. -/
theorem exists_witness {n m d : ℕ} (u : Fin n → F) (hu : ∀ i, u i ≠ 0) (hn : 0 < n)
    (hm : 2*n ≤ m+1) (hc : 2*n-3 < ringChar F) (hd : d ≤ n*(m-n))
    (hp : d < ringChar F) (h₂ : n=2 → d+1 < ringChar F) :
    ∃ t : Fin n → ℕ, (∀ i, t i < m) ∧ (∑ i, t i) = (∑ j : Fin n, j.val) + d ∧ (fallMatrix u t).det ≠ 0 := by
  change Witness u m d
  induction n using Nat.strong_induction_on generalizing d with
  | h n ih =>
    match n with
    | 0 => omega
    | 1 => exact ⟨fun _ => d,by intro _; change d < m; simp at hd; omega,by simp,by simp [fallMatrix]⟩
    | 2 => exact base_two u hu (by omega) hd (h₂ rfl)
    | r+3 =>
      apply add_two u hu hd (by omega) (by omega) hp (by omega)
      intro u' hu' d' hd' hp'
      exact ih (r+1) (by omega) u' hu' (by omega) (by omega) (by omega) hd' (by omega) (by omega)

/-- Direct cardinality bound. This equal-grid argument only needs `2*n-3 < p`;
`min` includes saturation, and no assumption `n*t < p` is made. -/
theorem card_wide {n t : ℕ} (A : Finset F) (w : Fin n → F) (hw : ∀ i, w i ≠ 0)
    (hn : 3 ≤ n) (hm : A.card = n+t) (ht : n-1 ≤ t) (hp : 2*n-3 < ringChar F) :
    min (ringChar F) (n*t+1) ≤ (sums A w).card := by
  apply Three.card_ge_of_matrix_witness A w hw _ (.inr (min_le_left ..))
  intro d hd
  apply exists_witness _ (fun i => inv_ne_zero (hw i)) (by omega) (by omega) hp
  · have := min_le_right (ringChar F) (n*t+1); rw [hm]; simpa using (show d ≤ n*t by omega)
  · have := min_le_left (ringChar F) (n*t+1); omega
  · omega

/-- Wide equal-input-set branch for the induction on arity. -/
theorem bound_wide {n t : ℕ} (A : Finset F) (w : Fin n → F) (hw : ∀ i, w i ≠ 0)
    (hn : 4 ≤ n) (hm : A.card = n+t) (ht : n-1 ≤ t) (hc : (n-1)*t+1 < ringChar F) : Bound A w := by
  have hprod := Nat.mul_le_mul_left (n-1) (show 2 ≤ t by omega)
  have hp : 2*n-3 < ringChar F := by omega
  have hnat := card_wide A w hw (by omega) hm ht hp
  have hne : ringChar F ≠ 0 := by omega
  have pen : penalty w = 0 := by simp [penalty, show n ≠ 2 by omega]
  unfold Bound lower; rw [if_neg hne,pen,sub_zero,hm,Nat.cast_add,add_sub_cancel_left]
  exact_mod_cast hnat

#print axioms extend_pair
#print axioms exists_witness
#print axioms card_wide
#print axioms bound_wide
end
end SunWeightedEH.Wide
