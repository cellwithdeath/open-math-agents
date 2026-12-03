import SunWeightedEH.Lowest
import SunWeightedEH.Coefficient
import SunWeightedEH.Statement
import Mathlib.Data.Fin.Embedding

/-! # A kernel proof of the subcritical block bound and the characteristic-zero conjecture

Combine the explicit lowest Vandermonde term with the grid coefficient theorem.
-/
namespace SunWeightedEH
open Finset MvPolynomial
noncomputable section
variable {F : Type*} [Field F]

/-- Fehér–Nagy gain for a block under the coefficient criterion's characteristic assumptions. -/
theorem block_subcritical {h : ℕ} (A : Finset F) (w : Fin h → F) (hA : h ≤ A.card)
    (hc : ringChar F = 0 ∨ (Lowest.unlike w < ringChar F ∧ h ≤ ringChar F)) :
    Lowest.unlike w < (sums A w).card := by
  obtain ⟨e,he,hn⟩ := Lowest.exists_lowest w
  exact Coefficient.card_gt_of_coeff A _ w e _ hA he hc hn (fun x hx hi =>
    mem_sums.mpr ⟨⟨fun i => ⟨x i,hx i⟩, fun _ _ eq => hi (congrArg Subtype.val eq)⟩,rfl⟩)

/-- Each original slot and each padded zero slot give a different unequal pair. -/
theorem cross_le_unlike {n t : ℕ} (w : Fin n → F) (hw : ∀ i, w i ≠ 0) :
    n*t ≤ Lowest.unlike (Fin.append w (fun _ : Fin t => 0)) := by
  classical
  let z := Fin.append w (fun _ : Fin t => 0)
  let e (p : Fin n × Fin t) : Fin (n+t) × Fin (n+t) := (p.1.castAdd t,Fin.natAdd n p.2)
  have he : Function.Injective e := by
    intro p q h
    have hp := congrArg Prod.fst h
    have hq := congrArg Prod.snd h
    exact Prod.ext ((Fin.castAddEmb t).injective hp) ((Fin.natAddEmb n).injective hq)
  have hmaps : Set.MapsTo e (univ : Finset (Fin n × Fin t))
      ((Lowest.pairs (n+t)).filter fun p => z p.2 ≠ z p.1) := by
    intro p _
    apply mem_filter.mpr
    constructor
    · apply mem_filter.mpr; refine ⟨mem_univ _,?_⟩
      change p.1.val < n + p.2.val; omega
    · simpa [e,z,Fin.append_left,Fin.append_right] using (hw p.1).symm
  simpa [Lowest.unlike,z] using card_le_card_of_injOn e hmaps he.injOn

lemma sums_append_subset {n t : ℕ} (A : Finset F) (w : Fin n → F) :
    sums A (Fin.append w (fun _ : Fin t => 0)) ⊆ sums A w := by
  intro z hz
  obtain ⟨e,rfl⟩ := mem_sums.mp hz
  refine mem_sums.mpr ⟨(Fin.castAddEmb t).trans e,?_⟩
  rw [Fin.sum_univ_add]
  simp [Fin.append_left,Fin.append_right,Fin.castAddEmb]; rfl

/-- Positive-characteristic inputs satisfy the full bound whenever the total unlike-pair
count of the padded list is strictly below the characteristic and the block fits. -/
theorem bound_of_subcritical {n t : ℕ} (A : Finset F) (w : Fin n → F) (hw : ∀ i, w i ≠ 0)
    (hm : A.card = n+t)
    (hc : ringChar F = 0 ∨ (Lowest.unlike (Fin.append w (fun _ : Fin t => 0)) < ringChar F ∧
      n+t ≤ ringChar F)) : Bound A w := by
  have h₁ := cross_le_unlike (t := t) w hw
  have h₂ := block_subcritical A (Fin.append w (fun _ : Fin t => 0)) hm.ge hc
  have h₃ := card_le_card (sums_append_subset (t := t) A w)
  apply (lower_le_size A w).trans
  rw [hm, Nat.cast_add,add_sub_cancel_left]
  exact_mod_cast (show n*t + 1 ≤ (sums A w).card by omega)

/-- The entire characteristic-zero branch, for any field and without any embedding in ℝ. -/
theorem bound_char_zero {n : ℕ} (A : Finset F) (w : Fin n → F) (hw : ∀ i, w i ≠ 0)
    (hc : ringChar F = 0) : Bound A w := by
  by_cases hm : A.card ≤ n
  · exact bound_of_card_le_arity A w hm
  · exact bound_of_subcritical (t := A.card - n) A w hw (by omega) (.inl hc)
end
end SunWeightedEH
#print axioms SunWeightedEH.block_subcritical
#print axioms SunWeightedEH.bound_char_zero
