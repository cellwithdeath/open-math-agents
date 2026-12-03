import SunWeightedEH.Boundary
import SunWeightedEH.Subcritical
import Mathlib.Tactic.FinCases

/-! # Two unlike pairs and nonconstant triples

Section 1 of `Sun_weighted_Erdos_Heilbronn_proof.md`. Each minor below permutes actual
inputs; other slots can remain fixed. No distinctness of labels across pairs is assumed. -/
namespace SunWeightedEH.Quartets
open Finset
noncomputable section
variable {I F : Type*} [Fintype I] [Field F]

private theorem distinct_minor {k : ℕ} (w : I → F) (y : I ↪ F) (e : Fin k ↪ I)
    (hinj : Function.Injective (w ∘ e))
    (hc : ringChar F = 0 ∨ ((Lowest.pairs k).card < ringChar F ∧ k ≤ ringChar F)) :
    (Lowest.pairs k).card < (Boundary.permSums w y).card := by
  classical
  have he : Lowest.unlike (w ∘ e) = (Lowest.pairs k).card := by
    unfold Lowest.unlike
    congr 1
    exact filter_true_of_mem (fun p hp => hinj.ne (mem_filter.mp hp).2.ne')
  let s := univ.map e
  have h := Boundary.card_minor w y 0 s e (by simp [s])
    (by intro i hi hn; exact (hn (by simpa [s] using hi)).elim)
  simp only [sub_zero] at h
  apply (he ▸ block_subcritical (s.map y) (w ∘ e) (by simp [s]) (he ▸ hc)).trans_le h

omit [Field F] in
open scoped Classical in
private theorem two_repeated {k : ℕ} (w : I → F) (e : Fin k ↪ I)
    (h : ¬Function.Injective (w ∘ e)) :
    ∃ c : F, 2 ≤ (univ.filter (fun i : I => w i = c)).card := by
  obtain ⟨i,j,hij,hne⟩ := Function.not_injective_iff.mp h
  refine ⟨w (e i), one_lt_card.mpr ⟨e i, by simp, e j, by simpa using hij.symm, e.injective.ne hne⟩⟩

private lemma three_pairs : (Lowest.pairs 3).card = 3 := by rw [Lowest.card_pairs]; decide
private lemma six_pairs : (Lowest.pairs 4).card = 6 := by rw [Lowest.card_pairs]; decide

/-- Three slots with any two different labels give at least three permutation values
in characteristic zero or larger than three. The labels need not all be different. -/
theorem triple (w : I → F) (y : I ↪ F) (e : Fin 3 ↪ I)
    (hvar : ∃ i j, w (e i) ≠ w (e j)) (hp : ringChar F = 0 ∨ 3 < ringChar F) :
    3 ≤ (Boundary.permSums w y).card := by
  classical
  by_cases hi : Function.Injective (w ∘ e)
  · have H := distinct_minor w y e hi (hp.imp_right (fun h => ⟨three_pairs ▸ h, by omega⟩))
    rw [three_pairs] at H; omega
  · obtain ⟨c,hc⟩ := two_repeated w e hi
    obtain ⟨i,j,hij⟩ := hvar
    obtain ⟨a,ha⟩ : ∃ a, w a ≠ c := by by_contra! h; exact hij ((h _).trans (h _).symm)
    have H := Boundary.one_minor w y c a ha
    omega

/-- Two disjoint unlike pairs. At p=5 this gives four actual values, at p≥7 or
in characteristic zero it gives five. It applies also inside a larger finite block. -/
theorem quartet (w : I → F) (y : I ↪ F) (e : Fin 4 ↪ I)
    (h01 : w (e 0) ≠ w (e 1)) (h23 : w (e 2) ≠ w (e 3))
    (hp : ringChar F = 0 ∨ ringChar F = 5 ∨ 7 ≤ ringChar F) :
    (if ringChar F = 5 then 4 else 5) ≤ (Boundary.permSums w y).card := by
  classical
  by_cases hi : Function.Injective (w ∘ e)
  · by_cases h5 : ringChar F = 5
    · rw [if_pos h5]
      let f : Fin 3 ↪ I := (Fin.castAddEmb 1).trans e
      have hf : Function.Injective (w ∘ f) := hi.comp (Fin.castAddEmb 1).injective
      have H := distinct_minor w y f hf (.inr ⟨by rw [three_pairs,h5]; decide, by omega⟩)
      rw [three_pairs] at H; omega
    · rw [if_neg h5]
      have H := distinct_minor w y e hi (hp.imp_right (fun h => ⟨by rw [six_pairs]; omega, by omega⟩))
      rw [six_pairs] at H; omega
  · obtain ⟨c,hc⟩ := two_repeated w e hi
    obtain ⟨i,hi',hwi⟩ : ∃ i : Fin 4, i.val < 2 ∧ w (e i) ≠ c := by
      by_cases h0 : w (e 0) = c
      · exact ⟨1, by decide, fun h => h01 (h0.trans h.symm)⟩
      · exact ⟨0, by decide, h0⟩
    obtain ⟨j,hj',hwj⟩ : ∃ j : Fin 4, 2 ≤ j.val ∧ w (e j) ≠ c := by
      by_cases h2 : w (e 2) = c
      · exact ⟨3, by decide, fun h => h23 (h2.trans h.symm)⟩
      · exact ⟨2, by decide, h2⟩
    have hij : i ≠ j := fun h => by subst j; omega
    have H := Boundary.two_minor w y c (e i) (e j) hwi hwj (e.injective.ne hij)
    dsimp only at H
    split at H
    · split <;> omega
    · split at H <;> split <;> omega

section NamedBlock
variable {J : Type*}

private def intoBlock {n : ℕ} (s : Finset J) (f : Fin n → J) (hinj : Function.Injective f)
    (hmem : ∀ i, f i ∈ s) : Fin n ↪ s :=
  ⟨fun i => ⟨f i,hmem i⟩, fun _ _ he => hinj (congrArg Subtype.val he)⟩

/-- Finset-block form, with no need to produce an equivalence or count the whole block. -/
theorem quartet_on (s : Finset J) (w : J → F) (y : J ↪ F) (f : Fin 4 → J)
    (hinj : Function.Injective f) (hmem : ∀ i, f i ∈ s)
    (h01 : w (f 0) ≠ w (f 1)) (h23 : w (f 2) ≠ w (f 3))
    (hp : ringChar F = 0 ∨ ringChar F = 5 ∨ 7 ≤ ringChar F) :
    (if ringChar F = 5 then 4 else 5) ≤ (Boundary.permSums (fun i : s => w i) (fun i : s => y i)).card :=
  quartet (fun i : s => w i) ((Function.Embedding.subtype (· ∈ s)).trans y)
    (intoBlock s f hinj hmem) h01 h23 hp

/-- Triple form for a named block, matching `Balanced.values` by definition. -/
theorem triple_on (s : Finset J) (w : J → F) (y : J ↪ F) (f : Fin 3 → J)
    (hinj : Function.Injective f) (hmem : ∀ i, f i ∈ s)
    (hvar : ∃ i j, w (f i) ≠ w (f j)) (hp : ringChar F = 0 ∨ 3 < ringChar F) :
    3 ≤ (Boundary.permSums (fun i : s => w i) (fun i : s => y i)).card :=
  triple (fun i : s => w i) ((Function.Embedding.subtype (· ∈ s)).trans y)
    (intoBlock s f hinj hmem) hvar hp

end NamedBlock

#print axioms quartet_on
#print axioms triple_on
#print axioms quartet
#print axioms triple
end
end SunWeightedEH.Quartets
