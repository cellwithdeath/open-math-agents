import Mathlib.Data.Fintype.Perm
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.CharP.Basic
import Mathlib.Algebra.Field.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Sun–Zhao Conjecture 1.1: statement and elementary reductions

Source: Sun and Zhao, arXiv:0810.0467v7, p. 3, (1.1).
`Conjecture11` is a proposition, not an assertion that the conjecture holds.
-/

namespace SunWeightedEH
open scoped BigOperators
noncomputable section
variable {F : Type*} [Field F]

/-- The image of all injections of the slots into `A`, with no condition on repetitions in `w`. -/
def sums {n : ℕ} (A : Finset F) (w : Fin n → F) : Finset F := by
  classical
  exact Finset.univ.image (fun e : Fin n ↪ A => ∑ i, w i * (e i : F))

@[simp] theorem mem_sums {n : ℕ} {A : Finset F} {w : Fin n → F} {z : F} :
    z ∈ sums A w ↔ ∃ e : Fin n ↪ A, ∑ i, w i * (e i : F) = z := by
  classical
  simp [sums]

/-- At arity two, `∑ i, w i = 0` says exactly that the two weights are opposite. -/
def penalty {n : ℕ} (w : Fin n → F) : ℤ := by
  classical
  exact if n = 2 ∧ ∑ i, w i = 0 then 1 else 0

/-- Use integers for `n * (|A| - n) + 1`. `ringChar F = 0` means there is no finite cap. -/
def lower {n : ℕ} (A : Finset F) (w : Fin n → F) : ℤ :=
  let b : ℤ := n * ((A.card : ℤ) - n) + 1
  if ringChar F = 0 then b else min ((ringChar F : ℤ) - penalty w) b

def Bound {n : ℕ} (A : Finset F) (w : Fin n → F) : Prop := lower A w ≤ ((sums A w).card : ℤ)

/-- The target is quantified over arbitrary fields in this universe, not just prime fields. -/
def Conjecture11.{v} : Prop := ∀ (K : Type v) [Field K] (n : ℕ), 0 < n →
  ∀ (A : Finset K) (w : Fin n → K), (∀ i, w i ≠ 0) → ringChar K ≠ n + 1 → Bound A w

lemma lower_le_size {n : ℕ} (A : Finset F) (w : Fin n → F) :
    lower A w ≤ (n : ℤ) * ((A.card : ℤ) - n) + 1 := by
  unfold lower
  split <;> simp

lemma lower_le_char {n : ℕ} (A : Finset F) (w : Fin n → F) (hp : ringChar F ≠ 0) :
    lower A w ≤ (ringChar F : ℤ) - penalty w := by simp [lower, hp]

lemma sums_nonempty_iff {n : ℕ} (A : Finset F) (w : Fin n → F) :
    (sums A w).Nonempty ↔ n ≤ A.card := by
  constructor
  · rintro ⟨z, hz⟩
    obtain ⟨e, -⟩ := mem_sums.1 hz
    simpa using Fintype.card_le_of_embedding e
  · intro h
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := Fin n) (β := A) (by simpa using h)
    exact ⟨_, mem_sums.2 ⟨e, rfl⟩⟩

theorem bound_of_card_le_arity {n : ℕ} (A : Finset F) (w : Fin n → F) (hm : A.card ≤ n) :
    Bound A w := by
  apply (lower_le_size A w).trans
  rcases hm.lt_or_eq with h | h
  · have hn : (1 : ℤ) ≤ n := by omega
    have hd : (A.card : ℤ) - n ≤ -1 := by omega
    nlinarith [mul_le_mul_of_nonneg_left hd (show (0 : ℤ) ≤ n by positivity),
      (show (0 : ℤ) ≤ (sums A w).card by positivity)]
  · have hpos := Finset.card_pos.mpr ((sums_nonempty_iff A w).mpr h.ge)
    simp only [h, sub_self, mul_zero, zero_add]
    exact_mod_cast hpos

/-- For one nonzero weight even the uncapped bound is an equality. -/
theorem card_sums_one (A : Finset F) (w : Fin 1 → F) (hw : w 0 ≠ 0) :
    (sums A w).card = A.card := by
  classical
  have heq : sums A w = A.image (fun x => w 0 * x) := by
    ext z
    constructor
    · intro hz
      obtain ⟨e, rfl⟩ := mem_sums.mp hz
      exact Finset.mem_image.mpr ⟨(e 0).val, (e 0).property, by simp⟩
    · intro hz
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
      let e : Fin 1 ↪ A := ⟨fun _ => ⟨x, hx⟩, fun _ _ _ => Subsingleton.elim _ _⟩
      exact mem_sums.mpr ⟨e, by rw [Fin.sum_univ_one]; rfl⟩
  rw [heq, Finset.card_image_of_injective _ (mul_right_injective₀ hw)]

theorem bound_one (A : Finset F) (w : Fin 1 → F) (hw : w 0 ≠ 0) : Bound A w := by
  apply (lower_le_size A w).trans
  rw [card_sums_one A w hw]
  push_cast
  omega

open scoped Classical in
/-- Padding by zero weights changes each assignment of the `n` slots into a full bijection.
Here `b` identifies a copy `Fin n ⊕ Z` of all slots with the input set. -/
theorem pad_by_zeros {n : ℕ} {Z : Type*} [Fintype Z] (A : Finset F) (w : Fin n → F)
    (b : (Fin n ⊕ Z) ≃ A) :
    sums A w = Finset.univ.image (fun σ : Equiv.Perm A =>
      ∑ j : Fin n ⊕ Z, Sum.elim w (fun _ => 0) j * (σ (b j) : F)) := by
  classical
  ext z
  rw [mem_sums, Finset.mem_image]
  constructor
  · rintro ⟨e, rfl⟩
    obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair (fun i => b (Sum.inl i)) e
      (b.injective.comp Sum.inl_injective) e.injective
    exact ⟨σ, Finset.mem_univ _, by simp [Fintype.sum_sum_type, hσ]⟩
  · rintro ⟨σ, -, rfl⟩
    exact ⟨⟨fun i => σ (b (Sum.inl i)), σ.injective.comp (b.injective.comp Sum.inl_injective)⟩,
      by simp [Fintype.sum_sum_type]⟩

/-- Adding the same weight to every slot of a full permutation adds a fixed constant. -/
theorem translate_full {I : Type*} [Fintype I] (w y : I → F) (c : F) (σ : Equiv.Perm I) :
    (∑ i, (w i + c) * y (σ i)) = (∑ i, w i * y (σ i)) + c * ∑ i, y i := by
  simp only [add_mul, Finset.sum_add_distrib, ← Finset.mul_sum, Equiv.sum_comp]

/-- Fixing the first slot
at `x` embeds the remaining sumset (up to a constant) into the original one. -/
theorem card_fix_first {n : ℕ} [DecidableEq F] (A : Finset F) (w : Fin (n+1) → F)
    (x : F) (hx : x ∈ A) :
    (sums (A.erase x) (fun i => w i.succ)).card ≤ (sums A w).card := by
  classical
  let S := sums (A.erase x) (fun i => w i.succ)
  have sub : S.image (fun z => w 0 * x + z) ⊆ sums A w := by
    intro z hz
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨e, rfl⟩ := mem_sums.mp hy
    let f : Fin n → A := fun i => ⟨(e i).val, Finset.mem_of_mem_erase (e i).property⟩
    have hf : Function.Injective f := by
      intro i j h
      exact e.injective (Subtype.ext (congrArg (fun v : A => (v : F)) h))
    have hx' : (⟨x,hx⟩ : A) ∉ Set.range f := by
      rintro ⟨i,hi⟩
      exact (Finset.mem_erase.mp (e i).property).1 (congrArg Subtype.val hi)
    let g : Fin (n+1) ↪ A := ⟨Fin.cons ⟨x,hx⟩ f, Fin.cons_injective_of_injective hx' hf⟩
    exact mem_sums.mpr ⟨g, by rw [Fin.sum_univ_succ]; rfl⟩
  have h := Finset.card_le_card sub
  rwa [Finset.card_image_of_injective _ (add_right_injective _)] at h

/-- Freeze all but one input. Distinct surviving inputs give distinct values in any field. -/
theorem card_ge_spare {n : ℕ} (A : Finset F) (w : Fin (n+1) → F) (hw : ∀ i, w i ≠ 0) :
    A.card - n ≤ (sums A w).card := by
  classical
  induction n generalizing A with
  | zero => simp [card_sums_one A w (hw 0)]
  | succ n ih =>
    by_cases hA : A.Nonempty
    · obtain ⟨x,hx⟩ := hA
      have h := ih (A.erase x) (fun i => w i.succ) (fun i => hw i.succ)
      have h' := card_fix_first A w x hx
      rw [Finset.card_erase_of_mem hx] at h
      omega
    · simp [Finset.not_nonempty_iff_eq_empty.mp hA]

lemma penalty_nonneg {n : ℕ} (w : Fin n → F) : 0 ≤ penalty w := by
  classical
  unfold penalty
  split <;> decide

/-- Unconditional positive-characteristic saturation when the single free slot suffices. -/
theorem bound_of_many_inputs {n : ℕ} (A : Finset F) (w : Fin (n+1) → F)
    (hw : ∀ i, w i ≠ 0) (hp : ringChar F ≠ 0) (hm : n + ringChar F ≤ A.card) : Bound A w := by
  have h := card_ge_spare A w hw
  have u := lower_le_char A w hp
  have v := penalty_nonneg w
  unfold Bound
  omega

/-- Characteristic two for every positive arity, over arbitrary extension fields as well. -/
theorem bound_char_two {n : ℕ} (A : Finset F) (w : Fin (n+1) → F)
    (hw : ∀ i, w i ≠ 0) (hp : ringChar F = 2) : Bound A w := by
  by_cases hm : A.card ≤ n+1
  · exact bound_of_card_le_arity A w hm
  · exact bound_of_many_inputs A w hw (by omega) (by omega)
end
end SunWeightedEH
