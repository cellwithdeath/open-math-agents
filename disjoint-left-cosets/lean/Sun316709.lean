import SunGeometry
import SunTiles

set_option synthInstance.maxSize 4096
namespace Sun316709
open scoped Pointwise
abbrev Outside := {w : K // w ∉ patch}
theorem card_outside : Fintype.card Outside = 1986 := by
  rw [Fintype.card_subtype_compl, Fintype.card_coe patch, cardK, card_patch]

inductive Place where
  | high (z : Fin 5) (i : Fin 29)
  | low (i : Fin 30)
  | vert (w : Outside)

def tile : Place → Tile
  | .high z i => horizontal (hi i) (hi_valid i) (level z)
  | .low i => horizontal (lo i) (lo_valid i) 1
  | .vert w => vertical w.val

private theorem hi_unique {i j : Fin 29} {w : K} (h : w ∈ (hi i).pts) (k : w ∈ (hi j).pts) : i=j := by
  by_contra hn; exact Finset.disjoint_left.mp (hi_sep i j hn) h k
private theorem lo_unique {i j : Fin 30} {w : K} (h : w ∈ (lo i).pts) (k : w ∈ (lo j).pts) : i=j := by
  by_contra hn; exact Finset.disjoint_left.mp (lo_sep i j hn) h k

theorem unique_place (p q : Place) (g : G) (h : g ∈ (tile p).cos) (k : g ∈ (tile q).cos) : p=q := by
  cases p with
  | high z i =>
    obtain ⟨hw,hz⟩ := (mem_horizontal ..).mp h
    cases q with
    | high t j =>
      obtain ⟨hw',ht⟩ := (mem_horizontal ..).mp k
      rw [level_inj (hz.symm.trans ht), hi_unique hw hw']
    | low j => exact False.elim (level_ne_one z (hz.symm.trans ((mem_horizontal ..).mp k).2))
    | vert v => exact False.elim (v.property ((mem_vertical ..).mp k ▸ hi_subset i hw))
  | low i =>
    obtain ⟨hw,hz⟩ := (mem_horizontal ..).mp h
    cases q with
    | high t j => exact False.elim (level_ne_one t (((mem_horizontal ..).mp k).2.symm.trans hz))
    | low j => rw [lo_unique hw ((mem_horizontal ..).mp k).1]
    | vert v => exact False.elim (v.property ((mem_vertical ..).mp k ▸ lo_subset i hw))
  | vert w =>
    have hw := (mem_vertical ..).mp h
    cases q with
    | high t j => exact False.elim (w.property (hw ▸ hi_subset j ((mem_horizontal ..).mp k).1))
    | low j => exact False.elim (w.property (hw ▸ lo_subset j ((mem_horizontal ..).mp k).1))
    | vert v => rw [show w=v from Subtype.ext (hw.symm.trans ((mem_vertical ..).mp k))]

/-- First the 2159 regular rows, then the two exceptional zero-layer rows. -/
abbrev Reg := (Fin 5 × Fin 29) ⊕ (Fin 28 ⊕ Outside)
theorem card_reg : Fintype.card Reg = 2159 := by
  simp only [Reg, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, card_outside]
noncomputable def regEquiv : Reg ≃ Fin 2159 := Fintype.equivFinOfCardEq card_reg

def regPlace : Reg → Place
  | .inl (z,i) => .high z i
  | .inr (.inl i) => .low ⟨i.val, by omega⟩
  | .inr (.inr w) => .vert w
noncomputable def place (i : Fin 2161) : Place :=
  if h : i.val < 2159 then regPlace (regEquiv.symm ⟨i.val,h⟩)
  else .low ⟨28+(i.val-2159), by omega⟩
noncomputable def num : Place → ℕ
  | .high z i => (regEquiv (.inl (z,i))).val
  | .low i => if h : i.val < 28 then (regEquiv (.inr (.inl ⟨i.val,h⟩))).val else 2159+(i.val-28)
  | .vert w => (regEquiv (.inr (.inr w))).val

theorem num_regular (r : Reg) : num (regPlace r) = (regEquiv r).val := by
  rcases r with ⟨z,i⟩ | (i | w)
  · rfl
  · simp [regPlace, num, i.isLt]
  · rfl

theorem num_place (i : Fin 2161) : num (place i) = i.val := by
  unfold place
  split_ifs with h
  · rw [num_regular, Equiv.apply_symm_apply]
  · simp only [num, show ¬28+(i.val-2159)<28 by omega, dite_false]; omega

theorem place_inj : Function.Injective place := by
  intro i j h; exact Fin.ext ((num_place i).symm.trans ((congrArg num h).trans (num_place j)))

noncomputable def row (i : Fin 2161) := tile (place i)
theorem disjoint_rows : Pairwise (fun i j => Disjoint (row i).cos (row j).cos) := by
  intro i j hij; apply Set.disjoint_left.mpr; intro x hx kx
  exact hij (place_inj (unique_place _ _ x hx kx))

theorem regular_card (r : Reg) : Nat.card (tile (regPlace r)).H = 6 := by
  rcases r with ⟨z,i⟩ | (i | w)
  · exact (card_horizontal ..).trans (hi_size i)
  · rw [regPlace, tile, card_horizontal, lo_size]; simp [i.isLt]
  · exact card_vertical w.val

def sizeAt (i : Fin 2161) := if i.val < 2159 then 6 else if i.val = 2159 then 2 else 3
def indexAt (i : Fin 2161) := if i.val < 2159 then 2160 else if i.val = 2159 then 6480 else 4320

theorem row_card (i : Fin 2161) : Nat.card (row i).H = sizeAt i := by
  unfold row place sizeAt
  by_cases h : i.val < 2159
  · simp only [h, dite_true, if_true]; exact regular_card _
  · simp only [h, dite_false, if_false, tile, card_horizontal, lo_size]
    split_ifs <;> omega

theorem row_index (i : Fin 2161) : (row i).H.index = indexAt i := by
  have h := (row i).H.card_mul_index
  rw [row_card, cardG] at h
  unfold sizeAt at h; unfold indexAt
  split_ifs at * <;> omega

theorem gcd_rows {i j : Fin 2161} (hij : i ≠ j) : (row i).H.index.gcd (row j).H.index = 2160 := by
  rw [row_index, row_index]; unfold indexAt
  have hn : i.val ≠ j.val := fun he => hij (Fin.ext he)
  split_ifs <;> first | decide | omega

/-- The index profile fixes all multiplicities by ordinary zero-based indexing. -/
theorem explicit_counterexample :
    ∃ (H : Fin 2161 → Subgroup G) (a : Fin 2161 → G),
      Pairwise (fun i j => Disjoint (a i • (H i : Set G)) (a j • (H j : Set G))) ∧
      (∀ i, (H i).index = indexAt i) ∧
      (∀ i j, i ≠ j → (H i).index.gcd (H j).index = 2160) :=
  ⟨fun i => (row i).H, fun i => (row i).a, disjoint_rows, row_index, fun _ _ => gcd_rows⟩

/-- Actual multiplicities of the mathlib subgroup indices, not just a sorted list of numbers. -/
theorem index_multiplicities :
    Nat.card {i : Fin 2161 // (row i).H.index = 2160} = 2159 ∧
    Nat.card {i : Fin 2161 // (row i).H.index = 6480} = 1 ∧
    Nat.card {i : Fin 2161 // (row i).H.index = 4320} = 1 := by
  have first (i : Fin 2161) : (row i).H.index = 2160 ↔ i.val < 2159 := by
    rw [row_index]; unfold indexAt; split_ifs <;> omega
  have second (i : Fin 2161) : (row i).H.index = 6480 ↔ i.val = 2159 := by
    rw [row_index]; unfold indexAt; split_ifs <;> omega
  have last (i : Fin 2161) : (row i).H.index = 4320 ↔ i.val = 2160 := by
    rw [row_index]; unfold indexAt; split_ifs <;> omega
  refine ⟨?_, ?_, ?_⟩
  · let f : {i : Fin 2161 // (row i).H.index = 2160} ≃ Fin 2159 :=
      { toFun := fun i => ⟨i.val.val, (first _).mp i.property⟩
        invFun := fun i => ⟨⟨i.val, by omega⟩, (first _).mpr i.isLt⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    exact (Nat.card_congr f).trans (Nat.card_fin _)
  · let f : {i : Fin 2161 // (row i).H.index = 6480} ≃ Unit :=
      { toFun := fun _ => ()
        invFun := fun _ => ⟨2159, (second _).mpr rfl⟩
        left_inv := fun i => Subtype.ext (Fin.ext ((second _).mp i.property).symm)
        right_inv := fun _ => rfl }
    simpa using Nat.card_congr f
  · let f : {i : Fin 2161 // (row i).H.index = 4320} ≃ Unit :=
      { toFun := fun _ => ()
        invFun := fun _ => ⟨2160, (last _).mpr rfl⟩
        left_inv := fun i => Subtype.ext (Fin.ext ((last _).mp i.property).symm)
        right_inv := fun _ => rfl }
    simpa using Nat.card_congr f

/-- Sun's general left-coset assertion, MO 316709: finite index, arbitrary group. -/
def SunDisjointLeftCosets : Prop :=
  ∀ (X : Type) [Group X] (k : ℕ), 1 < k → ∀ (H : Fin k → Subgroup X) (a : Fin k → X),
    (∀ i, (H i).FiniteIndex) →
    Pairwise (fun i j => Disjoint (a i • (H i : Set X)) (a j • (H j : Set X))) →
    ∃ i j : Fin k, i < j ∧ k ≤ (H i).index.gcd (H j).index

theorem not_sun_disjoint_left_cosets : ¬ SunDisjointLeftCosets := by
  intro conjecture
  obtain ⟨H, a, hd, _, hg⟩ := explicit_counterexample
  obtain ⟨i, j, hlt, hn⟩ := conjecture G 2161 (by decide) H a (fun i => inferInstance) hd
  rw [hg i j (ne_of_lt hlt)] at hn; omega

#print axioms explicit_counterexample
#print axioms not_sun_disjoint_left_cosets
end Sun316709
