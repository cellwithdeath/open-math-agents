import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Tactic.Linarith
import Mathlib.GroupTheory.GroupAction.SubMulAction.Combination
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Perm
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators

/-!
# Block packing for weighted permutation sums

Section 6 of the candidate manuscript `Sun_weighted_Erdos_Heilbronn_proof.md`.
The capacity of a block of size `h` is `h.choose 2`.
-/

namespace SunWeightedEH.Packing

private theorem twice_choose_succ (k : ℕ) : (k+1).choose 2 * 2 = (k+1)*k := by
  simpa using (Nat.add_one_mul_choose_eq k 1).symm

private theorem capacity_lower (t j : ℕ) :
    t * (2*t+j+1) ≤ (2*t+j+1).choose 2 := by
  nlinarith [twice_choose_succ (2*t+j), Nat.zero_le ((2*t+j+1)*j)]

private theorem capacity_upper {t j n : ℕ} (ht : 2 ≤ t) (hj : j ≤ t)
    (hn : 3*t+1+2*j ≤ n) : (2*t+j+1).choose 2 ≤ (n-1)*t+1 := by
  have hnt : 3*t+2*j ≤ n-1 := by omega
  have hprod := Nat.mul_le_mul_right t hnt
  have hsq := Nat.mul_le_mul hj (Nat.succ_le_succ hj)
  obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le ht
  nlinarith [twice_choose_succ (2*(2+u)+j), Nat.zero_le (u*u)]

/-- When `n > 3*t`, the slots have positive, nearly equal block sizes with
sufficient total pair capacity and strictly subcritical individual capacities. -/
theorem exists_block_sizes {n t p : ℕ} (ht : 2 ≤ t) (hn : 3*t < n)
    (hp : (n-1)*t+1 < p) :
    ∃ L : List ℕ, L.sum = n+t ∧ t*(n+t-1) ≤ (L.map (fun h => h.choose 2)).sum ∧
      (∀ h ∈ L, 0 < h ∧ h.choose 2 < p) ∧ (∀ a ∈ L, ∀ b ∈ L, a ≤ b+1) := by
  by_cases hboundary : n = 3*t+1
  · subst n
    refine ⟨[2*t, 2*t+1], by simp; omega, ?_, ?_, ?_⟩
    · have hh : (2*t-1)+1 = 2*t := by omega
      have hh' := twice_choose_succ (2*t-1)
      rw [hh] at hh'
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
      have hd : 3*t+1+t-1 = 4*t := by omega
      rw [hd]
      nlinarith [twice_choose_succ (2*t), congrArg (fun x => 2*t*x) hh]
    · have hcap : (2*t+1).choose 2 < p := by
        simpa using (lt_of_le_of_lt (capacity_upper (j := 0) ht (by omega) (by omega : 3*t+1+2*0 ≤ 3*t+1)) hp)
      intro h hh
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
      rcases hh with rfl | rfl
      · exact ⟨by omega, lt_of_le_of_lt (Nat.choose_le_choose 2 (by omega)) hcap⟩
      · exact ⟨by omega, hcap⟩
    · simp; omega
  · let c := 2*t+1
    let m := n+t
    let s := m/c
    let R := m%c
    let a := R/s
    let b := R%s
    have hc : 0 < c := by dsimp [c]; omega
    have hs : 2 ≤ s := (Nat.le_div_iff_mul_le hc).mpr (by dsimp [m,c]; omega)
    have hmc : R+c*s = m := Nat.mod_add_div m c
    have hR : R < c := Nat.mod_lt m hc
    have hba : b+s*a = R := Nat.mod_add_div R s
    have hb : b < s := Nat.mod_lt R (by omega)
    let H := 2*t+a+1
    let L := List.replicate (s-b) H ++ List.replicate b (H+1)
    have hsum : L.sum = m := by
      simp only [L, List.sum_append, List.sum_replicate, nsmul_eq_mul]
      have heq : s-b+b = s := by omega
      dsimp [H]; dsimp [c] at hmc
      nlinarith [congrArg (fun x => x*(2*t+a+1)) heq]
    have htwo : 2*a ≤ s*a := Nat.mul_le_mul_right a hs
    have htwo' : 2*c ≤ c*s := by simpa [Nat.mul_comm] using Nat.mul_le_mul_right c hs
    have hmem : ∀ h ∈ L, ∃ j, h=2*t+j+1 ∧ 2*j ≤ R+1 ∧ a ≤ j ∧ j ≤ a+1 := by
      intro h hh
      simp only [L, List.mem_append, List.mem_replicate] at hh
      rcases hh with ⟨_, rfl⟩ | ⟨hb', rfl⟩
      · exact ⟨a, rfl, by omega, le_rfl, by omega⟩
      · exact ⟨a+1, by dsimp [H]; omega, by omega, by omega, le_rfl⟩
    refine ⟨L, hsum, ?_, ?_, ?_⟩
    · have htotal (K : List ℕ) (hK : ∀ h ∈ K, t*h ≤ h.choose 2) :
          t*K.sum ≤ (K.map (fun h => h.choose 2)).sum := by
        induction K with
        | nil => simp
        | cons x l ih =>
          simpa [Nat.mul_add] using Nat.add_le_add (hK x (by simp)) (ih (fun h hh => hK h (by simp [hh])))
      have hk := htotal L (by
        intro h hh
        obtain ⟨j, rfl, _⟩ := hmem h hh
        exact capacity_lower t j)
      rw [hsum] at hk
      exact (Nat.mul_le_mul_left t (Nat.sub_le (n+t) 1)).trans hk
    · intro h hh
      obtain ⟨j, rfl, hj, _⟩ := hmem h hh
      have hbase : 4*t+2 ≤ c*s := calc
        _ = 2*c := by dsimp [c]; omega
        _ ≤ c*s := htwo'
      dsimp [c] at hR; change R+c*s = n+t at hmc
      exact ⟨by omega, lt_of_le_of_lt (capacity_upper ht (by omega) (by omega)) hp⟩
    · intro x hx y hy
      obtain ⟨j, rfl, _, _, _⟩ := hmem x hx
      obtain ⟨k, rfl, _, _, _⟩ := hmem y hy
      omega


open Finset
open scoped BigOperators

private theorem orbit_sum_identity {G X : Type*} [Group G] [Fintype G] [Fintype X]
    [MulAction G X] [MulAction.IsPretransitive G X] (f : X → ℕ) (x : X) :
    Fintype.card X * (∑ g : G, f (g • x)) = Fintype.card G * ∑ y : X, f y := by
  have heq (y : X) : (∑ g : G, f (g • x)) = ∑ g : G, f (g • y) := by
    obtain ⟨k, rfl⟩ := MulAction.exists_smul_eq G x y
    simpa only [← mul_smul, Equiv.coe_mulRight] using (Equiv.sum_comp (Equiv.mulRight k) (fun g : G => f (g • x))).symm
  calc
    _ = ∑ _y : X, ∑ g : G, f (g • x) := by simp
    _ = ∑ y : X, ∑ g : G, f (g • y) := Finset.sum_congr rfl fun y _ => heq y
    _ = ∑ g : G, ∑ y : X, f (g • y) := Finset.sum_comm
    _ = ∑ _g : G, ∑ y : X, f y := by
      apply Finset.sum_congr rfl; intro g _
      exact Equiv.sum_comp (MulAction.toPerm g) f
    _ = _ := by simp

variable {α ι W : Type*} [Fintype α] [DecidableEq α]

/-- Unordered pairs of distinct slots contained in a specified block. -/
noncomputable def blockPairs (B : Finset α) : Finset (Set.powersetCard α 2) :=
  Finset.univ.filter fun q => q.val ⊆ B

@[simp] theorem card_blockPairs (B : Finset α) : (blockPairs B).card = B.card.choose 2 := by
  classical
  let e : Set.powersetCard α 2 ↪ Finset α := ⟨Subtype.val, Subtype.val_injective⟩
  have he : (blockPairs B).map e = B.powersetCard 2 := by
    ext s
    simp only [Finset.mem_map, blockPairs, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_powersetCard]
    constructor
    · rintro ⟨q, hq, rfl⟩; exact ⟨hq, q.prop⟩
    · rintro ⟨hs, hc⟩; exact ⟨⟨s, hc⟩, hs, rfl⟩
  simpa using congrArg Finset.card he

/-- Two slots of unequal weight, counted once regardless of their order. -/
noncomputable def unlikePairs (w : α → W) : Finset (Set.powersetCard α 2) := by
  classical
  exact Finset.univ.filter fun q => ∃ x ∈ q.val, ∃ y ∈ q.val, w x ≠ w y

omit [DecidableEq α] in
theorem mem_unlikePairs (w : α → W) (q : Set.powersetCard α 2) :
    q ∈ unlikePairs w ↔ ∃ x ∈ q.val, ∃ y ∈ q.val, w x ≠ w y := by
  classical
  simp [unlikePairs]

/-- Number of unlike pairs in `B` after assigning its slots by `σ`. -/
noncomputable def internalCount (w : α → W) (B : Finset α) (σ : Equiv.Perm α) : ℕ := by
  classical
  exact ((blockPairs B).filter fun q => σ • q ∈ unlikePairs w).card

/-- The group-action definition counts exactly the two-element subsets of the actual
block whose two assigned weights differ. This version needs no group-action notation. -/
theorem internalCount_eq_card [DecidableEq W] (w : α → W) (B : Finset α) (σ : Equiv.Perm α) :
    internalCount w B σ = ((B.powersetCard 2).filter fun s =>
      ∃ x ∈ s, ∃ y ∈ s, w (σ x) ≠ w (σ y)).card := by
  classical
  have htest (q : Set.powersetCard α 2) : σ • q ∈ unlikePairs w ↔
      ∃ x ∈ q.val, ∃ y ∈ q.val, w (σ x) ≠ w (σ y) := by
    rw [mem_unlikePairs]
    simp only [Set.powersetCard.coe_smul, Finset.mem_smul_finset]
    constructor
    · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, hab⟩
      exact ⟨a, ha, b, hb, hab⟩
    · rintro ⟨a, ha, b, hb, hab⟩
      exact ⟨σ a, ⟨a, ha, rfl⟩, σ b, ⟨b, hb, rfl⟩, hab⟩
  unfold internalCount
  apply Finset.card_bij (fun q _ => q.val)
  · intro q hq
    obtain ⟨hB, hU⟩ := Finset.mem_filter.mp hq
    exact Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
      ⟨(Finset.mem_filter.mp hB).2, q.prop⟩, (htest q).mp hU⟩
  · exact fun _ _ _ _ h => Subtype.ext h
  · intro s hs
    obtain ⟨hB, hU⟩ := Finset.mem_filter.mp hs
    obtain ⟨hsub, hc⟩ := Finset.mem_powersetCard.mp hB
    let q : Set.powersetCard α 2 := ⟨s, hc⟩
    exact ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsub⟩,
      (htest q).mpr hU⟩, rfl⟩

/-- Clearing the denominator of the exact expectation over slot permutations.
No disjointness is required for this identity: shared pairs are counted in each block. -/
theorem permutation_double_count [Fintype ι] (w : α → W) (B : ι → Finset α) :
    (Fintype.card α).choose 2 * (∑ σ : Equiv.Perm α, ∑ i, internalCount w (B i) σ) =
      Fintype.card (Equiv.Perm α) * (∑ i, (B i).card.choose 2) * (unlikePairs w).card := by
  classical
  let X := Set.powersetCard α 2
  let G := Equiv.Perm α
  let _ : MulAction.IsPretransitive G X := Set.powersetCard.isPretransitive
  let f : X → ℕ := fun q => if q ∈ unlikePairs w then 1 else 0
  have hf : (∑ q, f q) = (unlikePairs w).card := by simp [f]
  have hX : Fintype.card X = (Fintype.card α).choose 2 := by
    simpa [X, Nat.card_eq_fintype_card] using Set.powersetCard.card α 2
  have hi (i : ι) : Fintype.card X * (∑ σ : G, internalCount w (B i) σ) =
      (B i).card.choose 2 * (Fintype.card G * (unlikePairs w).card) := by
    have hh (σ : G) : internalCount w (B i) σ = ∑ q ∈ blockPairs (B i), f (σ • q) := by
      simp [internalCount, f]
    simp_rw [hh]
    rw [Finset.sum_comm, Finset.mul_sum]
    simp_rw [orbit_sum_identity (G := G) f, hf]
    simp
  calc
    _ = ∑ i, Fintype.card X * (∑ σ : Equiv.Perm α, internalCount w (B i) σ) := by
      rw [hX, Finset.sum_comm, Finset.mul_sum]
    _ = ∑ i, (B i).card.choose 2 * (Fintype.card G * (unlikePairs w).card) :=
      Finset.sum_congr rfl fun i _ => hi i
    _ = _ := by rw [← Finset.sum_mul]; ac_rfl

/-- The multiplicity cap gives the full unlike-pair lower bound by counting incidences. -/
theorem card_unlikePairs_lower [DecidableEq W] (w : α → W) {t n : ℕ}
    (hm : Fintype.card α = n+t)
    (hcap : ∀ x, (Finset.univ.filter fun y => w x = w y).card ≤ t) :
    (n+t)*n ≤ 2*(unlikePairs w).card := by
  classical
  let U := unlikePairs w
  have hdeg (x : α) : n ≤ (U.filter fun q => x ∈ q.val).card := by
    let D := Finset.univ.filter fun y => w x ≠ w y
    have hd : n ≤ D.card := by
      have hh := (Finset.univ : Finset α).card_filter_add_card_filter_not (fun y => w x = w y)
      rw [Finset.card_univ, hm] at hh
      have := hcap x
      change _ + D.card = _ at hh
      omega
    have hne (y : D) : w x ≠ w y := (Finset.mem_filter.mp y.prop).2
    let e (y : D) : Set.powersetCard α 2 :=
      ⟨{x, y.val}, Finset.card_pair (fun hxy => hne y (congrArg w hxy))⟩
    have hhit (y : D) : e y ∈ U.filter fun q => x ∈ q.val := by
      refine Finset.mem_filter.mpr ⟨?_, by simp [e]⟩
      exact (mem_unlikePairs w _).mpr ⟨x, by simp [e], y.val, by simp [e], hne y⟩
    let inj (y : D) : ↥(U.filter fun q => x ∈ q.val) := ⟨e y, hhit y⟩
    have hinj : Function.Injective inj := by
      intro y z he
      have he' : (e y).val = (e z).val := congrArg (fun v => v.val.val) he
      have hy : y.val ∈ (e z).val := he' ▸ (show y.val ∈ (e y).val by simp [e])
      apply Subtype.ext
      simpa [e, (show y.val ≠ x from fun h => hne y (congrArg w h.symm))] using hy
    exact hd.trans (by simpa only [Fintype.card_coe] using Fintype.card_le_of_injective inj hinj)
  calc
    _ = ∑ _x : α, n := by simp [hm]
    _ ≤ ∑ x : α, (U.filter fun q => x ∈ q.val).card := Finset.sum_le_sum fun x _ => hdeg x
    _ = ∑ x : α, ∑ q ∈ U, if x ∈ q.val then 1 else 0 := by simp
    _ = ∑ q ∈ U, ∑ x : α, if x ∈ q.val then 1 else 0 := Finset.sum_comm
    _ = _ := by simp [U, Nat.mul_comm]

/-- A single permuted block cannot contain more unlike pairs than its capacity. -/
theorem internalCount_le_capacity (w : α → W) (B : Finset α) (σ : Equiv.Perm α) :
    internalCount w B σ ≤ B.card.choose 2 := by
  classical
  unfold internalCount
  exact (Finset.card_filter_le ..).trans_eq (card_blockPairs B)

/-- If the capacities suffice, a single assignment realizes the target `n*t`. -/
theorem exists_good_permutation [Fintype ι] [DecidableEq W] (w : α → W)
    (B : ι → Finset α) {n t : ℕ} (hm : Fintype.card α = n+t) (h2 : 2 ≤ n+t)
    (hcap : ∀ x, (Finset.univ.filter fun y => w x = w y).card ≤ t)
    (hB : t*(n+t-1) ≤ ∑ i, (B i).card.choose 2) :
    ∃ σ : Equiv.Perm α, n*t ≤ ∑ i, internalCount w (B i) σ := by
  classical
  let C := (n+t).choose 2
  let K := ∑ i, (B i).card.choose 2
  let D := (unlikePairs w).card
  have hC : 0 < C := Nat.choose_pos h2
  have hc2 : C*2 = (n+t)*(n+t-1) := by
    have hsucc : n+t-1+1 = n+t := by omega
    simpa only [hsucc] using twice_choose_succ (n+t-1)
  have hk : C*(n*t) ≤ K*D := by
    apply Nat.le_of_mul_le_mul_left (c := 2) _ (by decide)
    calc
      2*(C*(n*t)) = (C*2)*(n*t) := by ac_rfl
      _ = (t*(n+t-1))*((n+t)*n) := by rw [hc2]; ac_rfl
      _ ≤ K*(2*D) := Nat.mul_le_mul hB (card_unlikePairs_lower w hm hcap)
      _ = 2*(K*D) := by ac_rfl
  have hid := permutation_double_count w B
  rw [hm] at hid
  have hmean : (∑ _σ : Equiv.Perm α, n*t) ≤ ∑ σ : Equiv.Perm α, ∑ i, internalCount w (B i) σ := by
    apply Nat.le_of_mul_le_mul_left (c := C) _ hC
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    calc
      C*(Fintype.card (Equiv.Perm α)*(n*t)) = Fintype.card (Equiv.Perm α)*(C*(n*t)) := by ac_rfl
      _ ≤ Fintype.card (Equiv.Perm α)*(K*D) := Nat.mul_le_mul_left _ hk
      _ = C*(∑ σ : Equiv.Perm α, ∑ i, internalCount w (B i) σ) := by simpa only [K, D, mul_assoc] using hid.symm
  obtain ⟨σ, _, hσ⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty hmean
  exact ⟨σ, hσ⟩

/-- The packing conclusion of Section 6. The blocks are an actual partition of the
slots, their sizes differ by at most one, and one permutation attains at least `n*t`
internal unlike pairs, with no block reaching the characteristic `p`. -/
theorem exists_packing [DecidableEq W] (w : α → W) {n t p : ℕ}
    (hm : Fintype.card α = n+t) (ht : 2 ≤ t) (hn : 3*t < n) (hp : (n-1)*t+1 < p)
    (hcap : ∀ x, (Finset.univ.filter fun y => w x = w y).card ≤ t) :
    ∃ (k : ℕ) (B : Fin k → Finset α) (σ : Equiv.Perm α),
      Pairwise (fun i j => Disjoint (B i) (B j)) ∧ Finset.univ.biUnion B = Finset.univ ∧
      (∀ i, (B i).Nonempty ∧ (B i).card.choose 2 < p) ∧
      (∀ i j, (B i).card ≤ (B j).card+1) ∧ n*t ≤ ∑ i, internalCount w (B i) σ := by
  classical
  obtain ⟨L, htotal, hsum, hlegal, hbal⟩ := exists_block_sizes ht hn hp
  let S := (i : Fin L.length) × Fin (L.get i)
  have hS : Fintype.card S = Fintype.card α := by
    simp only [S, Fintype.card_sigma, Fintype.card_fin, ← List.sum_ofFn, List.ofFn_get, hm, htotal]
  let E := Fintype.equivOfCardEq hS
  let emb (i : Fin L.length) : Fin (L.get i) ↪ α :=
    ⟨fun x => E (⟨i,x⟩ : S), fun _ _ he => sigma_mk_injective (β := fun j : Fin L.length => Fin (L.get j)) (E.injective he)⟩
  let B (i : Fin L.length) := Finset.univ.map (emb i)
  have hcard (i : Fin L.length) : (B i).card = L.get i := by simp [B]
  have hB : t*(n+t-1) ≤ ∑ i, (B i).card.choose 2 := by
    simp_rw [hcard]
    rw [← List.sum_ofFn]
    simp only [List.get_eq_getElem]
    rw [List.ofFn_getElem_eq_map L (fun h : ℕ => h.choose 2)]
    exact hsum
  obtain ⟨σ, hσ⟩ := exists_good_permutation w B hm (by omega) hcap hB
  refine ⟨L.length, B, σ, ?_, ?_, ?_, ?_, hσ⟩
  · intro i j hij
    apply Finset.disjoint_left.mpr
    intro x hxi hxj
    obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp hxi
    obtain ⟨b, _, he⟩ := Finset.mem_map.mp hxj
    exact hij (congrArg Sigma.fst (E.injective he).symm)
  · apply Finset.eq_univ_of_forall
    intro x
    let z := E.symm x
    exact Finset.mem_biUnion.mpr ⟨z.1, Finset.mem_univ _, Finset.mem_map.mpr
      ⟨z.2, Finset.mem_univ _, E.apply_symm_apply x⟩⟩
  · intro i
    rw [← Finset.card_pos, hcard]
    exact hlegal _ (List.get_mem L i)
  · intro i j
    rw [hcard, hcard]
    exact hbal _ (List.get_mem L i) _ (List.get_mem L j)

#print axioms exists_block_sizes
#print axioms internalCount_eq_card
#print axioms permutation_double_count
#print axioms card_unlikePairs_lower
#print axioms exists_packing

end SunWeightedEH.Packing