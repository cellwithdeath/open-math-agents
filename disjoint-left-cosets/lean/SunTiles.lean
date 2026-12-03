import SunPerm
import Mathlib.Data.Finset.Disjoint
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 1000000
namespace Sun316709
-- P label 3i+j; Q label 2i+j; K label 12p+q.
def readK (n : ℕ) : K :=
  let p := n / 12
  let q := n % 12
  ((a5 (p/3), Multiplicative.ofAdd (p : ZMod 3)),
   (s3 (q/2), Multiplicative.ofAdd (q : ZMod 2)))

def r3 : Array (List ℕ) := #[[0,4,8],[37,50,54],[6,51,78],[36,75,108],[7,65,144]]
def b3 : Array (List ℕ) := #[[37,51,65],[4,50,75],[3,54,108],[36,78,144],[6,7,8]]
def d2 : Array (List ℕ) := #[[0,1],[2,3],[4,6],[7,10],[8,9]]
def t3 : Array (List ℕ) := #[[0,6,8],[1,7,9],[2,4,10]]
def box (x y : List ℕ) := x.flatMap fun p => y.map fun q => 12*p+q
def e (i : ℕ) := 36*i+3
/-- Regular nonzero-layer rows (U), or zero-layer rows (V, then the two exceptions). -/
def labels (u : Bool) (i : ℕ) : List ℕ :=
  if i < 25 then box ((if u then b3 else r3)[i/5]?.getD []) (d2[i%5]?.getD [])
  else if i < 28 then box (if u then [0,39] else [39,3]) (t3[i-25]?.getD [])
  else if u then [0,7,10,27,30,33].map e
  else if i=28 then [1,10].map e else [27,30,33].map e

def kr (u : Bool) (i : ℕ) : Row K :=
  let l := labels u i
  ⟨readK (l.headD 0), (l.map readK).toFinset⟩
abbrev hi (i : Fin 29) := kr true i.val
abbrev lo (i : Fin 30) := kr false i.val

def patch : Finset K := Finset.univ.biUnion (fun i : Fin 29 => (hi i).pts)
theorem hi_subset (i : Fin 29) : (hi i).pts ⊆ patch := by
  intro x hx; exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hx⟩

local instance kEq : DecidableEq K := inferInstance
local instance (r : Row K) (u : K) : Decidable (u ∈ r.norm) := Finset.decidableMem _ _
local instance (r : Row K) : Decidable (r.Valid) := by
  unfold Row.Valid
  letI : Decidable (∀ x ∈ r.norm, x⁻¹ ∈ r.norm) := @Finset.decidableDforallFinset _ _ _ (fun a _ => inferInstance)
  letI (x : K) : Decidable (∀ y ∈ r.norm, x*y ∈ r.norm) := @Finset.decidableDforallFinset _ _ _ (fun a _ => inferInstance)
  letI : Decidable (∀ x ∈ r.norm, ∀ y ∈ r.norm, x*y ∈ r.norm) := @Finset.decidableDforallFinset _ _ _ (fun a _ => inferInstance)
  infer_instance

-- Only local horizontal tiles need a finite certificate; the vertical family is proved symbolically.
theorem hi_valid : ∀ i : Fin 29, (hi i).Valid := by native_decide
theorem lo_valid : ∀ i : Fin 30, (lo i).Valid := by native_decide
theorem hi_size : ∀ i : Fin 29, (hi i).pts.card = 6 := by native_decide
theorem lo_size : ∀ i : Fin 30, (lo i).pts.card =
    (if i.val < 28 then 6 else if i.val=28 then 2 else 3) := by native_decide
theorem hi_sep : ∀ i j : Fin 29, i ≠ j → Disjoint (hi i).pts (hi j).pts := by native_decide
theorem lo_sep : ∀ i j : Fin 30, i ≠ j → Disjoint (lo i).pts (lo j).pts := by native_decide
theorem lo_subset : ∀ i : Fin 30, (lo i).pts ⊆ patch := by native_decide

theorem card_patch : patch.card = 174 := by
  rw [patch, Finset.card_biUnion (by intro i _ j _ hij; exact hi_sep i j hij)]
  simp [hi_size]

end Sun316709
