import SunBase
namespace Sun316709
open scoped Pointwise
structure Tile where
  a : G
  H : Subgroup G

def Tile.cos (t : Tile) := t.a • (t.H : Set G)
def horizontal (r : Row K) (h : r.Valid) (z : Cy 6) : Tile :=
  ⟨(r.a, z), (r.sub h).prod ⊥⟩
def vertical (w : K) : Tile := ⟨(w, 1), (⊥ : Subgroup K).prod ⊤⟩

theorem mem_horizontal (r : Row K) (h : r.Valid) (z : Cy 6) (g : G) :
    g ∈ (horizontal r h z).cos ↔ g.1 ∈ r.pts ∧ g.2=z := by
  rw [← r.mem_cos h, Set.mem_smul_set_iff_inv_smul_mem, Tile.cos,
    Set.mem_smul_set_iff_inv_smul_mem]
  change (r.a⁻¹ * g.1 ∈ r.sub h ∧ z⁻¹ * g.2 ∈ (⊥ : Subgroup (Cy 6))) ↔ _
  simp [inv_mul_eq_one, eq_comm]

theorem mem_vertical (w : K) (g : G) : g ∈ (vertical w).cos ↔ g.1=w := by
  rw [Tile.cos, Set.mem_smul_set_iff_inv_smul_mem]
  change (w⁻¹ * g.1 ∈ (⊥ : Subgroup K) ∧ _ ∈ (⊤ : Subgroup (Cy 6))) ↔ _
  simp [inv_mul_eq_one, eq_comm]

theorem card_horizontal (r : Row K) (h : r.Valid) (z : Cy 6) :
    Nat.card (horizontal r h z).H = r.pts.card := by
  change Nat.card ((r.sub h).prod (⊥ : Subgroup (Cy 6))) = _
  rw [Nat.card_congr ((r.sub h).prodEquiv (⊥ : Subgroup (Cy 6))).toEquiv,
    Nat.card_prod, Subgroup.card_bot, mul_one, r.card_sub]

theorem card_vertical (w : K) : Nat.card (vertical w).H = 6 := by
  change Nat.card ((⊥ : Subgroup K).prod (⊤ : Subgroup (Cy 6))) = _
  rw [Nat.card_congr ((⊥ : Subgroup K).prodEquiv (⊤ : Subgroup (Cy 6))).toEquiv,
    Nat.card_prod, Subgroup.card_bot, Subgroup.card_top, one_mul]
  exact Nat.card_zmod 6

def level (z : Fin 5) : Cy 6 := Multiplicative.ofAdd (show Fin 6 from ⟨z.val+1, by omega⟩)
theorem level_inj : Function.Injective level := by
  intro i j h
  have := congrArg (fun t : Fin 6 => t.val) (show (⟨i.val+1, by omega⟩ : Fin 6) = ⟨j.val+1, by omega⟩ from h)
  apply Fin.ext; dsimp at this; omega
theorem level_ne_one (z : Fin 5) : level z ≠ 1 := by
  intro h
  have := congrArg (fun t : Fin 6 => t.val) (show (⟨z.val+1, by omega⟩ : Fin 6) = 0 from h)
  dsimp at this; omega
end Sun316709
