import Mathlib.GroupTheory.SpecificGroups.Alternating
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.NormNum

/-! We use mathlib's alternating and symmetric groups and additive cyclic factors
written multiplicatively. All cosets below are **left** translates. -/
namespace Sun316709
open scoped Pointwise
abbrev Cy (n : ℕ) := Multiplicative (ZMod n)
abbrev P := alternatingGroup (Fin 5) × Cy 3
abbrev Q := Equiv.Perm (Fin 3) × Cy 2
abbrev K := P × Q
abbrev G := K × Cy 6

theorem cardK : Fintype.card K = 2160 := by
  simp only [K, P, Q, Cy, Fintype.card_prod, card_alternatingGroup, Fintype.card_fin,
    Fintype.card_multiplicative, ZMod.card, Fintype.card_perm]
  decide

theorem cardG : Nat.card G = 12960 := by
  rw [Nat.card_eq_fintype_card, Fintype.card_prod, cardK, Fintype.card_multiplicative, ZMod.card]

/-- A finite row with a distinguished representative (not assumed valid). -/
structure Row (X : Type) where
  a : X
  pts : Finset X

namespace Row
variable {X : Type} [Group X] [DecidableEq X]
def norm (r : Row X) : Finset X := r.pts.image (r.a⁻¹ * ·)
abbrev Valid (r : Row X) : Prop := 1 ∈ r.norm ∧
  (∀ x ∈ r.norm, x⁻¹ ∈ r.norm) ∧ (∀ x ∈ r.norm, ∀ y ∈ r.norm, x * y ∈ r.norm)

def sub (r : Row X) (h : r.Valid) : Subgroup X where
  carrier := ↑r.norm
  one_mem' := h.1
  inv_mem' := fun hx => h.2.1 _ hx
  mul_mem' := fun hx hy => h.2.2 _ hx _ hy

theorem mem_cos (r : Row X) (h : r.Valid) (x : X) :
    x ∈ r.a • (r.sub h : Set X) ↔ x ∈ r.pts := by
  rw [Set.mem_smul_set_iff_inv_smul_mem]
  change r.a⁻¹ * x ∈ r.pts.image (r.a⁻¹ * ·) ↔ _
  simp

theorem card_sub (r : Row X) (h : r.Valid) : Nat.card (r.sub h) = r.pts.card := by
  change Nat.card ↥r.norm = _
  rw [Nat.card_eq_fintype_card, Fintype.card_coe]
  exact Finset.card_image_of_injective _ (mul_right_injective r.a⁻¹)
end Row
end Sun316709
