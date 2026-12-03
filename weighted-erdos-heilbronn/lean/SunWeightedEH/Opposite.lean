import SunWeightedEH.Statement
import SunWeightedEH.External
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! # The opposite-weight exception in arity two

For distinct `x,y`, the resulting set is a nonzero dilation of `(A - A) \ {0}`.
The field Cauchy–Davenport bound gives the exceptional cap `p - 1`.
-/
namespace SunWeightedEH
open scoped Pointwise
noncomputable section
variable {F : Type*} [Field F]

theorem mem_sums_two {A : Finset F} {w : Fin 2 → F} {z : F} :
    z ∈ sums A w ↔ ∃ x ∈ A, ∃ y ∈ A, x ≠ y ∧ w 0*x + w 1*y = z := by
  rw [mem_sums]
  constructor
  · rintro ⟨e,rfl⟩
    refine ⟨e 0,(e 0).property,e 1,(e 1).property,?_,(Fin.sum_univ_two (fun i => w i * (e i : F))).symm⟩
    intro H
    have h : (0 : Fin 2) = 1 := e.injective (Subtype.ext H)
    exact (by decide : (0 : Fin 2) ≠ 1) h
  · rintro ⟨x,hx,y,hy,hxy,rfl⟩
    let f : Fin 2 → A := fun i => if i = 0 then ⟨x,hx⟩ else ⟨y,hy⟩
    have H : (⟨x,hx⟩ : A) ≠ ⟨y,hy⟩ := fun h => hxy (congrArg Subtype.val h)
    have hf : Function.Injective f := by
      intro i j h
      fin_cases i <;> fin_cases j <;> simp_all [f, Ne.symm H]
    let e : Fin 2 ↪ A := ⟨f,hf⟩
    refine ⟨e,?_⟩
    rw [Fin.sum_univ_two]
    rfl

/-- Exact cardinality of the restricted opposite-weight sumset, including empty input. -/
theorem card_opposite [DecidableEq F] (A : Finset F) (w : Fin 2 → F)
    (ha : w 0 ≠ 0) (hab : w 0 + w 1 = 0) :
    (sums A w).card = ((A-A).erase 0).card := by
  classical
  have hb : w 1 = -w 0 := by rw [add_comm] at hab; exact eq_neg_of_add_eq_zero_left hab
  have eqs : sums A w = ((A-A).erase 0).image (fun t => w 0 * t) := by
    ext z
    rw [mem_sums_two, Finset.mem_image]
    constructor
    · rintro ⟨x,hx,y,hy,hxy,rfl⟩
      exact ⟨x-y, Finset.mem_erase.mpr ⟨sub_ne_zero.mpr hxy, Finset.mem_sub.mpr ⟨x,hx,y,hy,rfl⟩⟩,
        by rw [hb]; ring⟩
    · rintro ⟨v,hv,rfl⟩
      obtain ⟨hv0,hv'⟩ := Finset.mem_erase.mp hv
      obtain ⟨x,hx,y,hy,rfl⟩ := Finset.mem_sub.mp hv'
      exact ⟨x,hx,y,hy,sub_ne_zero.mp hv0,by rw [hb]; ring⟩
  rw [eqs, Finset.card_image_of_injective _ (mul_right_injective₀ ha)]

/-- The published exceptional case, proved over every field, without excluding characteristic 3. -/
theorem bound_two_opposite (A : Finset F) (w : Fin 2 → F) (ha : w 0 ≠ 0)
    (hab : w 0 + w 1 = 0) : Bound A w := by
  classical
  by_cases hs : A.card ≤ 2
  · exact bound_of_card_le_arity A w hs
  have hA : A.Nonempty := Finset.card_pos.mp (by omega)
  let x := hA.choose
  have hx : x ∈ A := hA.choose_spec
  have hz : 0 ∈ A-A := Finset.mem_sub.mpr ⟨x,hx,x,hx,sub_self x⟩
  have hpen : penalty w = 1 := by simp [penalty, Fin.sum_univ_two, hab]
  unfold Bound
  rw [card_opposite A w ha hab, Finset.card_erase_of_mem hz]
  by_cases hp : ringChar F = 0
  · have : CharP F 0 := hp ▸ (inferInstance : CharP F (ringChar F))
    have := CharP.charP_to_charZero F
    have h := field_cauchy_davenport_charZero hA hA.neg
    rw [Finset.card_neg, ← sub_eq_add_neg] at h
    simp [lower]
    omega
  · have h := field_cauchy_davenport_posChar (p := ringChar F) (Nat.pos_of_ne_zero hp) hA hA.neg
    rw [Finset.card_neg, ← sub_eq_add_neg] at h
    simp [lower,hp,hpen]
    omega

end
end SunWeightedEH
#print axioms SunWeightedEH.bound_two_opposite
