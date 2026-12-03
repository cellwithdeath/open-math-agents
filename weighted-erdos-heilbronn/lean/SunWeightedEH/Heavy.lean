import Mathlib.Tactic.Zify
import SunWeightedEH.Reduction
import SunWeightedEH.Boundary

/-! # Reduction at a repeated dominant nonzero weight

Translate the padded permutation by that weight; invoke the induction hypothesis on the
remaining slots, whose arity is strictly smaller. The binary penalty cannot be triggered.
-/
namespace SunWeightedEH
open Finset
noncomputable section
variable {F : Type*} [Field F]

open scoped Classical in
theorem bound_of_heavy {n t : ℕ} (A : Finset F) (w : Fin n → F) (hw : ∀ i, w i ≠ 0)
    (hm : A.card = n+t) (ht : 2 ≤ t) (hp : A.card < ringChar F) (ih : Smaller F n)
    (c : F) (heavy : t < (univ.filter (fun i => c = w i)).card) : Bound A w := by
  classical
  let J : Finset (Fin n) := univ.filter (fun i => c = w i)
  let M := J.card
  have hM : t < M := heavy
  have hMn : M ≤ n := by simpa [M] using J.card_le_univ
  have hc : c ≠ 0 := by
    obtain ⟨i,hi⟩ := card_pos.mp (show 0 < J.card by change 0 < M; omega)
    exact (mem_filter.mp hi).2 ▸ hw i
  let z := Fin.append w (fun _ : Fin t => 0)
  let O : Finset (Fin (n+t)) := univ.filter (fun i => z i ≠ c)
  let k := O.card
  have hcount : (univ.filter (fun i => z i = c)).card = M := by
    change _ = (univ.filter (fun i => c = w i)).card
    rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_add]
    simp [z, hc.symm, eq_comm]
  have hk : k+M = n+t := by
    have h := card_filter_add_card_filter_not (s := (univ : Finset (Fin (n+t)))) (fun i => z i = c)
    rw [hcount,card_univ,Fintype.card_fin] at h
    change O.card+M = _
    exact (Nat.add_comm ..).trans h
  have hklt : k < n := by omega
  have htk : t ≤ k := by omega
  let f : Fin k ↪ Fin (n+t) := O.equivFin.symm.toEmbedding.trans (Function.Embedding.subtype _)
  have hf (i : Fin k) : z (f i) ≠ c := (mem_filter.mp (O.equivFin.symm i).property).2
  let v (i : Fin k) := z (f i) - c
  let e := (A.equivFinOfCardEq hm).symm
  let y : Fin (n+t) ↪ F := e.toEmbedding.trans (Function.Embedding.subtype _)
  obtain ⟨B,hB,hminor⟩ := Boundary.card_minor_gain z y c f hf
  rw [hcount] at hB
  change (sums B v).card ≤ (Boundary.permSums z (fun i => (e i : F))).card at hminor
  rw [Boundary.permSums_eq_sums A z e] at hminor
  have hcard := card_le_card (sums_append_subset (t := t) A w)
  have hle : (sums B v).card ≤ (sums A w).card := hminor.trans hcard
  have hpen : penalty v = 0 := by
    by_cases h2 : k = 2
    · have hM' : M = n := by omega
      have hJ : J = univ := J.card_eq_iff_eq_univ.mp (by simpa [M] using hM')
      have hall (i : Fin n) : c = w i := (mem_filter.mp (show i ∈ J by rw [hJ]; simp)).2
      have hzz (i : Fin (n+t)) : z i = c ∨ z i = 0 := by
        refine Fin.addCases (fun j => Or.inl ?_) (fun j => Or.inr ?_) i
        · simp [z,← hall j]
        · simp [z]
      have hv (i : Fin k) : v i = -c := by simp [v,(hzz (f i)).resolve_left (hf i)]
      have hnon : (2 : F) ≠ 0 := by
        intro H
        have he := (ringChar.spec F 2).mp (by simpa using H)
        have := Nat.le_of_dvd (by decide : 0 < 2) he
        omega
      have hs : ∑ i, v i ≠ 0 := by
        simp only [hv,sum_const,card_univ,Fintype.card_fin,h2,nsmul_eq_mul,Nat.cast_ofNat]
        exact mul_ne_zero hnon (neg_ne_zero.mpr hc)
      simp [penalty,hs]
    · simp [penalty,h2]
  have hbase := ih k hklt (by omega) B v (fun i => sub_ne_zero.mpr (hf i)) (by omega)
  have hp0 : ringChar F ≠ 0 := by omega
  have hprod : n*t ≤ k*M := by
    zify at hk hM hMn ⊢
    have eq := congrArg (fun a : ℤ => a * M) hk
    nlinarith [mul_nonneg (sub_nonneg.mpr hM.le) (sub_nonneg.mpr hMn)]
  unfold Bound lower at hbase ⊢
  rw [if_neg hp0,hpen,sub_zero,hB,Nat.cast_add,add_sub_cancel_right] at hbase
  rw [if_neg hp0,hm,Nat.cast_add,add_sub_cancel_left]
  apply le_trans (min_le_min (by have := penalty_nonneg w; omega) ?_) (hbase.trans (by exact_mod_cast hle))
  exact_mod_cast (Nat.add_le_add_right hprod 1)
end
end SunWeightedEH
#print axioms SunWeightedEH.bound_of_heavy
