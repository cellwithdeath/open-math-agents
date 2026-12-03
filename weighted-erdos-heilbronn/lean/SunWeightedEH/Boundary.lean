import SunWeightedEH.Binary
import Mathlib.Tactic.FinCases

/-! # Concentrated permutation blocks for the Sun–Zhao boundary reduction

The slots form an arbitrary finite type. The inputs are actually permuted, and a
subblock of outliers is varied while all other outliers stay at their original inputs.
-/
namespace SunWeightedEH.Boundary
open Finset
noncomputable section
variable {F I : Type*} [Field F] [Fintype I]

def permSums (w y : I → F) : Finset F := by
  classical
  exact univ.image fun σ : Equiv.Perm I => ∑ i, w i * y (σ i)

@[simp] theorem mem_permSums (w y : I → F) (z : F) :
    z ∈ permSums w y ↔ ∃ σ : Equiv.Perm I, (∑ i, w i * y (σ i)) = z := by
  classical
  simp [permSums]

/-- Freeze the complement of `s`. Within `s` only the slots `f` have nonzero translated weight.
Every restricted sum on the inputs of `s` occurs up to the same additive constant. -/
theorem card_minor {k : ℕ} (w : I → F) (y : I ↪ F) (c : F) (s : Finset I)
    (f : Fin k ↪ I) (hf : ∀ i, f i ∈ s) (hw : ∀ i ∈ s, i ∉ Set.range f → w i = c) :
    (sums (s.map y) (fun i => w (f i) - c)).card ≤ (permSums w y).card := by
  classical
  let T := (univ : Finset (Fin k)).map f
  let v (i : I) := w i - c
  let C := (∑ i ∈ sᶜ, v i * y i) + c * ∑ i, y i
  let d (i : Fin k) : s := ⟨f i, hf i⟩
  have hd : Function.Injective d := fun _ _ h => f.injective (congrArg Subtype.val h)
  let E := Finset.equivMap y s
  let S := sums (s.map y) (fun i => w (f i) - c)
  have inc : S.image (· + C) ⊆ permSums w y := by
    intro z hz
    obtain ⟨z,hzin,rfl⟩ := mem_image.mp hz
    obtain ⟨e,he⟩ := (mem_sums (A := s.map y) (w := fun i => w (f i) - c) (z := z)).mp hzin
    obtain ⟨τ,hτ⟩ := Equiv.Perm.exists_extending_pair d (fun i => E.symm (e i)) hd
      (E.symm.injective.comp e.injective)
    let σ := τ.viaFintypeEmbedding (Function.Embedding.subtype (· ∈ s))
    have hσ (i : Fin k) : y (σ (f i)) = (e i : F) := by
      have h := Equiv.Perm.viaFintypeEmbedding_apply_image τ (Function.Embedding.subtype (· ∈ s)) (d i)
      change σ (f i) = ((τ (d i) : s) : I) at h
      rw [h, hτ]
      exact congrArg Subtype.val (E.apply_symm_apply (e i))
    have hrest (i : I) (hi : i ∉ s) : σ i = i :=
      Equiv.Perm.viaFintypeEmbedding_apply_notMem_range τ _ (by simpa using hi)
    have hsub : ∑ i ∈ T, v i * y (σ i) = ∑ i ∈ s, v i * y (σ i) := by
      apply sum_subset
      · intro i hi; obtain ⟨j,-,rfl⟩ := mem_map.mp hi; exact hf j
      · intro i hi hnot
        have hnr : i ∉ Set.range f := by simpa [T] using hnot
        simp [v, hw i hi hnr]
    rw [← he]
    change _ ∈ univ.image (fun ρ : Equiv.Perm I => ∑ i, w i * y (ρ i))
    refine mem_image.mpr ⟨σ, mem_univ _, ?_⟩
    calc
      (∑ i, w i * y (σ i)) = (∑ i, v i * y (σ i)) + c * ∑ i, y i := by
        simpa [v] using translate_full v y c σ
      _ = (∑ i ∈ T, v i * y (σ i)) + (∑ i ∈ sᶜ, v i * y i) + c * ∑ i, y i := by
        rw [← sum_add_sum_compl s (fun i => v i * y (σ i)), ← hsub]
        congr 2
        apply sum_congr rfl; intro i hi
        rw [hrest i (mem_compl.mp hi)]
      _ = _ := by simp [T, hσ, v, C, add_assoc]
  have h := card_le_card inc
  rwa [card_image_of_injective _ (add_left_injective C)] at h

open scoped Classical in
/-- Vary any selected outliers on all majority inputs and their own inputs. -/
theorem card_minor_gain {k : ℕ} (w : I → F) (y : I ↪ F) (c : F) (f : Fin k ↪ I)
    (hf : ∀ i, w (f i) ≠ c) : ∃ A : Finset F,
    A.card = (univ.filter (fun i => w i = c)).card + k ∧
    (sums A (fun i => w (f i) - c)).card ≤ (permSums w y).card := by
  classical
  let J := univ.filter (fun i => w i = c)
  let T := (univ : Finset (Fin k)).map f
  let s := J ∪ T
  have dis : Disjoint J T := by
    apply disjoint_left.mpr
    intro i hi ht
    obtain ⟨j,-,rfl⟩ := mem_map.mp ht
    exact hf j (mem_filter.mp hi).2
  refine ⟨s.map y, ?_, card_minor w y c s f ?_ ?_⟩
  · simp [s,card_union_of_disjoint dis,T,J]
  · intro i; exact mem_union_right J (mem_map.mpr ⟨i,mem_univ _,rfl⟩)
  · intro i hi hnr
    rcases mem_union.mp hi with hi | hi
    · exact (mem_filter.mp hi).2
    · obtain ⟨j,-,rfl⟩ := mem_map.mp hi
      exact (hnr ⟨j,rfl⟩).elim

open scoped Classical in
/-- A single unfrozen outlier gives `M+1` distinct actual outputs. -/
theorem one_minor (w : I → F) (y : I ↪ F) (c : F) (i : I) (hi : w i ≠ c) :
    (univ.filter (fun j => w j = c)).card + 1 ≤ (permSums w y).card := by
  let f : Fin 1 ↪ I := ⟨fun _ => i, fun _ _ _ => Subsingleton.elim _ _⟩
  obtain ⟨A,hA,h⟩ := card_minor_gain w y c f (fun _ => hi)
  rw [card_sums_one _ _ (sub_ne_zero.mpr hi), hA] at h
  exact h

open scoped Classical in
/-- The binary minor bound with its exact positive-characteristic penalty. -/
theorem two_minor (w : I → F) (y : I ↪ F) (c : F) (i j : I) (hi : w i ≠ c)
    (hj : w j ≠ c) (hne : i ≠ j) :
    let M := (univ.filter (fun k => w k = c)).card
    let p := ringChar F
    let e : ℤ := if (w i - c) + (w j - c) = 0 then 1 else 0
    (if p = 0 then 2*(M : ℤ)+1 else min ((p : ℤ)-e) (2*(M : ℤ)+1)) ≤ ((permSums w y).card : ℤ) := by
  classical
  let g : Fin 2 → I := ![i,j]
  have hg : Function.Injective g := by
    intro a b hab; fin_cases a <;> fin_cases b <;> simp_all [g]
  let f : Fin 2 ↪ I := ⟨g,hg⟩
  have hnc (a : Fin 2) : w (f a) ≠ c := by fin_cases a <;> assumption
  obtain ⟨A,hA,h⟩ := card_minor_gain w y c f hnc
  have hB := bound_two A (fun a => w (f a)-c) (fun a => sub_ne_zero.mpr (hnc a))
  unfold Bound lower at hB
  have hpen : penalty (fun a => w (f a)-c) = (if (w i-c)+(w j-c)=0 then 1 else 0 : ℤ) := by
    simp only [penalty, Fin.sum_univ_two, true_and]
    rfl
  rw [hpen,hA] at hB
  push_cast at hB
  dsimp only
  have h' : ((sums A (fun a => w (f a)-c)).card : ℤ) ≤ ((permSums w y).card : ℤ) := by exact_mod_cast h
  split at hB <;> rename_i hp <;> simp only [hp, if_true, if_false] <;> omega

omit [Fintype I] in
private lemma exists_weighted_pair (w : I → F) (c : F) (O : Finset I)
    (ho : ∀ i ∈ O, w i ≠ c) (hO : 2 < O.card) (hp : 2 < ringChar F) :
    ∃ i ∈ O, ∃ j ∈ O, i ≠ j ∧ (w i - c) + (w j - c) ≠ 0 := by
  obtain ⟨i,j,k,hi,hj,hk,hij,hik,hjk⟩ := two_lt_card_iff.mp hO
  have htwo : (2 : F) ≠ 0 := by
    exact_mod_cast ((CharP.cast_eq_zero_iff F (ringChar F) 2).not.mpr
      (Nat.not_dvd_of_pos_of_lt (by decide) hp))
  by_cases h₁ : (w i-c)+(w j-c)=0
  · by_cases h₂ : (w i-c)+(w k-c)=0
    · refine ⟨j,hj,k,hk,hjk,?_⟩
      intro h₃
      apply (mul_ne_zero htwo (sub_ne_zero.mpr (ho i hi)))
      linear_combination h₁+h₂-h₃
    · exact ⟨i,hi,k,hk,hik,h₂⟩
  · exact ⟨i,hi,j,hj,hij,h₁⟩

open scoped Classical in
/-- Concentrated boundary lemma. At `m=p` the only extra case to exclude is exactly two
opposite outliers. The majority estimate is stated as `m ≤ 2M+1`, the only inequality
needed, so it also covers a few of the more evenly distributed blocks. -/
theorem concentrated (w : I → F) (y : I ↪ F) (c : F)
    (hmajor : Fintype.card I ≤ 2*(univ.filter (fun i => w i = c)).card+1)
    (hvar : ∃ i, w i ≠ c)
    (heq : Fintype.card I = ringChar F → (univ.filter (fun i => w i ≠ c)).card = 2 →
      ∃ i j, w i ≠ c ∧ w j ≠ c ∧ i ≠ j ∧ (w i - c) + (w j - c) ≠ 0) :
    (if ringChar F = 0 then Fintype.card I else min (Fintype.card I) (ringChar F)) ≤
      (permSums w y).card := by
  classical
  let M := (univ.filter (fun i => w i = c)).card
  let O := univ.filter (fun i => w i ≠ c)
  let m := Fintype.card I
  let p := ringChar F
  have htotal : M + O.card = m := by simpa [M,O,m] using
    (card_filter_add_card_filter_not (s := (univ : Finset I)) (fun i => w i = c))
  have hM : m ≤ 2*M+1 := hmajor
  change (if p = 0 then m else min m p) ≤ _
  obtain ⟨i, hi⟩ := hvar
  have one : M+1 ≤ (permSums w y).card := one_minor w y c i hi
  by_cases trivialBound : (if p = 0 then m else min m p) ≤ M+1
  · exact trivialBound.trans one
  have hO : 1 < O.card := by split at trivialBound <;> omega
  have ho (j) (hj : j ∈ O) : w j ≠ c := (mem_filter.mp hj).2
  obtain ⟨a,ha,b,hb,hab⟩ := one_lt_card.mp hO
  have twoBound (s t : I) (hs : w s ≠ c) (ht : w t ≠ c) (hne : s ≠ t) :
      (if p = 0 then 2*(M : ℤ)+1 else min ((p : ℤ)-(if (w s-c)+(w t-c)=0 then 1 else 0))
        (2*(M : ℤ)+1)) ≤ ((permSums w y).card : ℤ) := two_minor w y c s t hs ht hne
  have two₀ := twoBound a b (ho a ha) (ho b hb) hab
  by_cases hzero : p=0
  · simp only [hzero, if_true] at two₀ ⊢; omega
  simp only [if_neg hzero] at trivialBound two₀ ⊢
  by_cases hless : m < p
  · split at two₀ <;> omega
  have hodd : 2 < p := by omega
  have pair : ∃ i j, w i ≠ c ∧ w j ≠ c ∧ i ≠ j ∧ (w i-c)+(w j-c) ≠ 0 := by
    by_cases hlarge : 2 < O.card
    · obtain ⟨s,hs,t,ht,hst,hn⟩ := exists_weighted_pair w c O ho hlarge hodd
      exact ⟨s,t,ho s hs,ho t ht,hst,hn⟩
    · have hm : m=p := by omega
      exact heq hm (show O.card = 2 by omega)
  obtain ⟨s,t,hs,ht,hst,hn⟩ := pair
  have hh := twoBound s t hs ht hst
  simp only [if_neg hzero,if_neg hn,sub_zero] at hh
  omega

open scoped Classical in
/-- The generic nonconstant concentrated boundary, away from equality with the characteristic. -/
theorem concentrated_ne (w : I → F) (y : I ↪ F) (c : F)
    (hmajor : Fintype.card I ≤ 2*(univ.filter (fun i => w i = c)).card+1)
    (hvar : ∃ i, w i ≠ c) (hne : Fintype.card I ≠ ringChar F) :
    (if ringChar F = 0 then Fintype.card I else min (Fintype.card I) (ringChar F)) ≤
      (permSums w y).card := concentrated w y c hmajor hvar (fun h => (hne h).elim)

open scoped Classical in
/-- At least three nonzero slots and at least two padded zeros rule out the exceptional
opposite pair at `m=p`. Both counting hypotheses hold in particular for `n≥4, t≥2`. -/
theorem concentrated_padded (w : I → F) (y : I ↪ F) (c : F)
    (hmajor : Fintype.card I ≤ 2*(univ.filter (fun i => w i = c)).card+1)
    (hn : 3 ≤ (univ.filter (fun i => w i ≠ 0)).card)
    (ht : 2 ≤ (univ.filter (fun i => w i = 0)).card) :
    (if ringChar F = 0 then Fintype.card I else min (Fintype.card I) (ringChar F)) ≤
      (permSums w y).card := by
  classical
  let Z := univ.filter (fun i => w i = 0)
  let N := univ.filter (fun i => w i ≠ 0)
  have hN : 3 ≤ N.card := hn
  have hZ : 1 < Z.card := ht
  obtain ⟨a,ha,b,hb,hab⟩ := one_lt_card.mp hZ
  have ha₀ : w a = 0 := (mem_filter.mp ha).2
  have hb₀ : w b = 0 := (mem_filter.mp hb).2
  have hvar : ∃ i, w i ≠ c := by
    by_cases hc : c=0
    · obtain ⟨i,hi⟩ := card_pos.mp (show 0 < N.card by omega)
      exact ⟨i, hc ▸ (mem_filter.mp hi).2⟩
    · exact ⟨a, by rw [ha₀]; exact Ne.symm hc⟩
  apply concentrated w y c hmajor hvar
  intro hm hO
  have hc : c ≠ 0 := by
    intro hh; subst c; change N.card = 2 at hO; omega
  have htot : Z.card+N.card = Fintype.card I := by
    simpa [Z,N] using (card_filter_add_card_filter_not (s := (univ : Finset I)) (fun i => w i=0))
  have htwo : (2 : F) ≠ 0 := by
    exact_mod_cast ((CharP.cast_eq_zero_iff F (ringChar F) 2).not.mpr
      (Nat.not_dvd_of_pos_of_lt (by decide) (by omega)))
  refine ⟨a,b,by simpa [ha₀] using hc.symm,by simpa [hb₀] using hc.symm,hab,?_⟩
  rw [ha₀,hb₀]
  intro h
  exact (mul_ne_zero htwo hc) (by linear_combination -h)

/-- The permutation image used above, for an enumeration of an input finset of full size,
is exactly the project's `sums`; this also permits arbitrary (including zero) weights. -/
theorem permSums_eq_sums {m : ℕ} (A : Finset F) (w : Fin m → F) (b : Fin m ≃ A) :
    permSums w (fun i => (b i : F)) = sums A w := by
  classical
  ext z
  rw [mem_permSums,mem_sums]
  constructor
  · rintro ⟨σ,rfl⟩
    exact ⟨(σ.trans b).toEmbedding,rfl⟩
  · rintro ⟨e,he⟩
    obtain ⟨σ,hσ⟩ := Equiv.Perm.exists_extending_pair (id : Fin m → Fin m)
      (fun i => b.symm (e i)) Function.injective_id (b.symm.injective.comp e.injective)
    refine ⟨σ,?_⟩
    simpa [show ∀ i, σ i = b.symm (e i) from hσ] using he

/-- Removing zero padding gives exactly the original restricted sumset, without any
assumption on the actual weights. -/
theorem permSums_pad_eq {n : ℕ} {Z : Type*} [Fintype Z] (A : Finset F) (w : Fin n → F)
    (b : (Fin n ⊕ Z) ≃ A) :
    permSums (Sum.elim w (fun _ : Z => 0)) (fun i => (b i : F)) = sums A w := by
  classical
  ext z
  rw [mem_permSums,mem_sums]
  constructor
  · rintro ⟨σ,hs⟩
    exact ⟨⟨fun i => b (σ (Sum.inl i)), b.injective.comp (σ.injective.comp Sum.inl_injective)⟩,
      by simpa [Fintype.sum_sum_type] using hs⟩
  · rintro ⟨e,hs⟩
    obtain ⟨σ,hσ⟩ := Equiv.Perm.exists_extending_pair (Sum.inl : Fin n → Fin n ⊕ Z)
      (fun i => b.symm (e i)) Sum.inl_injective (b.symm.injective.comp e.injective)
    exact ⟨σ,by simpa [Fintype.sum_sum_type,hσ] using hs⟩

open scoped Classical in
/-- Concentrated boundary directly on `sums A w`, including the size-equals-characteristic
case if there are at least two unused inputs. Only `t=1` needs the excluded equality. -/
theorem card_sums_concentrated {n t : ℕ} (A : Finset F) (w : Fin n → F) (hw : ∀ i, w i ≠ 0)
    (hn : 3 ≤ n) (ht : 0 < t) (hm : A.card = n+t) (c : F)
    (hmajor : n+t ≤ 2*(univ.filter (fun i : Fin n ⊕ Fin t => Sum.elim w (fun _ => 0) i = c)).card+1)
    (heq : t = 1 → ringChar F ≠ n+1) :
    (if ringChar F = 0 then A.card else min A.card (ringChar F)) ≤ (sums A w).card := by
  classical
  let u := Sum.elim w (fun _ : Fin t => (0 : F))
  let b : (Fin n ⊕ Fin t) ≃ A := Fintype.equivOfCardEq (by simp [hm])
  let y : (Fin n ⊕ Fin t) ↪ F := b.toEmbedding.trans (Function.Embedding.subtype (· ∈ A))
  have HH : (permSums u y) = sums A w := permSums_pad_eq A w b
  have cardI : Fintype.card (Fin n ⊕ Fin t) = n+t := by simp
  have hcon : Fintype.card (Fin n ⊕ Fin t) ≤ 2*(univ.filter (fun i => u i=c)).card+1 := by
    rw [cardI]; exact hmajor
  have hvar : ∃ i, u i ≠ c := by
    by_cases hc : c = 0
    · exact ⟨Sum.inl ⟨0,by omega⟩, hc ▸ hw _⟩
    · exact ⟨Sum.inr ⟨0,ht⟩,Ne.symm hc⟩
  have h := concentrated_ne u y c hcon hvar
  by_cases he : t=1
  · have hneq : Fintype.card (Fin n ⊕ Fin t) ≠ ringChar F := by
      rw [cardI,he]; exact Ne.symm (heq he)
    simpa only [HH,cardI,hm] using h hneq
  · have hz : (univ.filter (fun i => u i=0)).card = t := by
      rw [card_filter, Fintype.sum_sum_type]; simp [u,hw]
    have hnon : (univ.filter (fun i => u i≠0)).card = n := by
      rw [card_filter,Fintype.sum_sum_type]; simp [u,hw]
    have hpadded := concentrated_padded u y c hcon (by rw [hnon]; exact hn) (by rw [hz]; omega)
    simpa only [HH,cardI,hm] using hpadded

open scoped Classical in
/-- For the two §1 boundary regimes the concentrated estimate proves the actual
Sun–Zhao bound: one spare input, or at least as many inputs as the positive characteristic. -/
theorem bound_concentrated {n t : ℕ} (A : Finset F) (w : Fin n → F) (hw : ∀ i, w i ≠ 0)
    (hn : 3 ≤ n) (ht : 0 < t) (hm : A.card = n+t) (c : F)
    (hmajor : n+t ≤ 2*(univ.filter (fun i : Fin n ⊕ Fin t => Sum.elim w (fun _ => 0) i = c)).card+1)
    (heq : ringChar F ≠ n+1) (hboundary : t=1 ∨ (0 < ringChar F ∧ ringChar F ≤ A.card)) : Bound A w := by
  have h := card_sums_concentrated A w hw hn ht hm c hmajor (fun _ => heq)
  have hsize := lower_le_size A w
  have hpen := penalty_nonneg w
  unfold Bound
  rcases hboundary with rfl | ⟨hp,hpA⟩
  · have hs : lower A w ≤ (A.card : ℤ) := by
      rw [hm] at hsize ⊢; push_cast at hsize ⊢; linarith
    by_cases hz : ringChar F=0
    · simp only [if_pos hz] at h; omega
    · have hh := lower_le_char A w hz
      simp only [if_neg hz] at h; omega
  · have hh := lower_le_char A w hp.ne'
    rw [if_neg hp.ne', min_eq_right hpA] at h
    omega

end
end SunWeightedEH.Boundary

#print axioms SunWeightedEH.Boundary.concentrated_ne
#print axioms SunWeightedEH.Boundary.concentrated_padded
#print axioms SunWeightedEH.Boundary.permSums_eq_sums


#print axioms SunWeightedEH.Boundary.card_sums_concentrated

#print axioms SunWeightedEH.Boundary.bound_concentrated
