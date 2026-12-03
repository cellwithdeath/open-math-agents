import SunWeightedEH.Packing
import SunWeightedEH.External
import SunWeightedEH.Statement
import SunWeightedEH.Subcritical
import Mathlib.Algebra.Group.Pointwise.Set.BigOperators

/-! # From independent subcritical blocks to the restricted weighted sumset

Section 6 of the candidate Sun–Erdős–Heilbronn manuscript. Blocks carry independently
chosen assignments on disjoint input sets; the joined assignment uses every slot once.
-/

namespace SunWeightedEH.Large

open Finset
open scoped BigOperators Pointwise
noncomputable section
variable {F α ι : Type*} [Field F]

omit [Field F] in
/-- Counting unlike pairs after enumerating a block gives exactly the packing gain.
The orientation on `Fin h` is used only to count each two-element subset once. -/
theorem unlike_eq_internalCount [Fintype α] [DecidableEq α] (B : Finset α)
    {h : ℕ} (e : Fin h ≃ B) (w : α → F) (σ : Equiv.Perm α) :
    Lowest.unlike (fun j => w (σ (e j))) = Packing.internalCount w B σ := by
  classical
  let u (i : Fin h) : α := e i
  have hu : Function.Injective u := Subtype.val_injective.comp e.injective
  let P (p : Fin h × Fin h) : Finset α := {u p.1, u p.2}
  have hpair {i j : Fin h} (hij : i < j) : (P (i,j)).card = 2 := card_pair (hu.ne hij.ne)
  rw [Packing.internalCount_eq_card, Lowest.unlike]
  apply card_bij (fun p _ => P p)
  · rintro ⟨i,j⟩ hp
    obtain ⟨hle,hne⟩ := mem_filter.mp hp
    have hij : i < j := (mem_filter.mp hle).2
    refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨?_, hpair hij⟩,u j, by simp [P],u i, by simp [P],hne⟩
    simp [P,u,insert_subset_iff]
  · rintro ⟨i,j⟩ hp ⟨k,l⟩ hq he
    have hij : i < j := (mem_filter.mp (mem_filter.mp hp).1).2
    have hkl : k < l := (mem_filter.mp (mem_filter.mp hq).1).2
    have hs : ({u i,u j} : Set α) = {u k,u l} := by
      simpa [P] using congrArg (fun s : Finset α => (s : Set α)) he
    rcases Set.pair_eq_pair_iff.mp hs with hs | hs
    · exact Prod.ext (hu hs.1) (hu hs.2)
    · have h1 := hu hs.1; have h2 := hu hs.2; omega
  · intro s hs
    obtain ⟨hB,x,hx,y,hy,hxy⟩ := mem_filter.mp hs
    obtain ⟨hsB,hcard⟩ := mem_powersetCard.mp hB
    let i := e.symm ⟨x,hsB hx⟩
    let j := e.symm ⟨y,hsB hy⟩
    have hix : u i = x := congrArg Subtype.val (e.apply_symm_apply _)
    have hjy : u j = y := congrArg Subtype.val (e.apply_symm_apply _)
    have hne : x ≠ y := fun h => hxy (congrArg (fun a => w (σ a)) h)
    have hij : i ≠ j := fun h => hne (hix.symm.trans ((congrArg u h).trans hjy))
    have hset : ({x,y} : Finset α) = s := eq_of_subset_of_card_le (by simp [insert_subset_iff,hx,hy])
      (by rw [hcard,card_pair hne])
    have hlabel : w (σ (e i)) ≠ w (σ (e j)) := by change w (σ (u i)) ≠ w (σ (u j)); rwa [hix,hjy]
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact ⟨(i,j),mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hlt⟩, hlabel.symm⟩,
        by simpa only [P,hix,hjy] using hset⟩
    · exact ⟨(j,i),mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hgt⟩, hlabel⟩,
        by simpa only [P,hix,hjy,pair_comm y x] using hset⟩

/-- Local injections glue on disjoint input blocks. Reindexing by `q` accounts for
all the original slots, so this is containment in the actual finite sumset. -/
theorem independent_blocks_subset [Fintype ι] [DecidableEq F] {m : ℕ} {h : ι → ℕ}
    (q : ((i : ι) × Fin (h i)) ≃ Fin m) (A : Finset F) (w : Fin m → F)
    (C : ι → Finset F) (hC : ∀ i, C i ⊆ A) (hdis : Pairwise fun i j => Disjoint (C i) (C j)) :
    (∑ i, sums (C i) (fun j => w (q ⟨i,j⟩))) ⊆ sums A w := by
  classical
  intro z hz
  let T (i : ι) := sums (C i) (fun j => w (q ⟨i,j⟩))
  change z ∈ ((∑ i, T i : Finset F) : Set F) at hz
  rw [Finset.coe_sum] at hz
  obtain ⟨b,hb,hbz⟩ := (Set.mem_fintype_sum _ _).mp hz
  have hex (i : ι) : ∃ d : Fin (h i) ↪ C i, ∑ j, w (q ⟨i,j⟩) * (d j : F) = b i := mem_sums.mp (hb i)
  choose d hd using hex
  let g (s : (i : ι) × Fin (h i)) : A := ⟨(d s.1 s.2).val, hC _ (d s.1 s.2).prop⟩
  have hg : Function.Injective g := by
    rintro ⟨i,a⟩ ⟨j,b'⟩ he
    have he' : (d i a).val = (d j b').val := congrArg Subtype.val he
    have hij : i = j := by
      by_contra hne
      exact Finset.disjoint_left.mp (hdis hne) (d i a).prop (he' ▸ (d j b').prop)
    subst j
    exact congrArg (Sigma.mk i) ((d i).injective (Subtype.ext he'))
  let f : Fin m ↪ A := q.symm.toEmbedding.trans ⟨g,hg⟩
  have hf (s) : f (q s) = g s := congrArg g (q.symm_apply_apply s)
  refine mem_sums.mpr ⟨f,?_⟩
  calc
    (∑ a, w a * (f a : F)) = ∑ s : (i : ι) × Fin (h i), w (q s) * (f (q s) : F) :=
      (Equiv.sum_comp q (fun a => w a * (f a : F))).symm
    _ = ∑ i, ∑ j, w (q ⟨i,j⟩) * (d i j : F) := by
      rw [Fintype.sum_sigma]
      exact sum_congr rfl fun i _ => sum_congr rfl fun j _ =>
        congrArg (fun a : A => w (q ⟨i,j⟩) * (a : F)) (hf ⟨i,j⟩)
    _ = z := by simpa only [hd] using hbz

/-- An enumeration of each block of a partition induces one bijection of all slots. -/
def partitionEquiv [Fintype ι] [Fintype α] (B : ι → Finset α)
    (hd : Pairwise fun i j => Disjoint (B i) (B j)) [DecidableEq α]
    (hc : univ.biUnion B = univ) : ((i : ι) × Fin (B i).card) ≃ α := by
  classical
  let f (s : (i : ι) × Fin (B i).card) : α := (B s.1).equivFin.symm s.2
  apply Equiv.ofBijective f
  constructor
  · rintro ⟨i,a⟩ ⟨j,b⟩ he
    have hi : f ⟨i,a⟩ ∈ B i := ((B i).equivFin.symm a).prop
    have hj : f ⟨j,b⟩ ∈ B j := ((B j).equivFin.symm b).prop
    have hij : i = j := by
      by_contra hne
      exact Finset.disjoint_left.mp (hd hne) hi (he ▸ hj)
    subst j
    exact congrArg (Sigma.mk i) ((B i).equivFin.symm.injective (Subtype.ext he))
  · intro x
    have hx : x ∈ univ.biUnion B := hc ▸ mem_univ x
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hx
    exact ⟨⟨i,(B i).equivFin ⟨x,hi⟩⟩, congrArg Subtype.val ((B i).equivFin.symm_apply_apply _)⟩

/-- At a zero label the padded fiber has exactly `t` slots; every other fiber
retains its original cardinality. -/
theorem padded_cap [DecidableEq F] {n t : ℕ} (w : Fin n → F) (hw : ∀ i, w i ≠ 0)
    (hcap : ∀ x : F, (univ.filter fun j => x = w j).card ≤ t) :
    let z := Fin.append w (fun _ : Fin t => (0 : F))
    ∀ i, (univ.filter fun j => z i = z j).card ≤ t := by
  classical
  let z := Fin.append w (fun _ : Fin t => (0 : F))
  change ∀ i, (univ.filter fun j => z i = z j).card ≤ t
  intro i
  let x := z i
  have he : (univ.filter fun j => x = z j).card =
      (univ.filter fun j => x = w j).card + (if x = 0 then t else 0) := by
    calc
      _ = ∑ j, if x = z j then (1 : ℕ) else 0 := (sum_boole ..).symm
      _ = _ := by
        rw [Fin.sum_univ_add]; by_cases hx : x = 0 <;> simp [z,Fin.append_left,Fin.append_right,hx]
  change (univ.filter fun j => x = z j).card ≤ t
  rw [he]
  by_cases hx : x = 0
  · simp [hx,fun j => (hw j).symm]
  · simpa [hx] using hcap x

/-- The large-arity packing bound on the actual full permutation sumset.
Here `n` and `t` are numerical packing parameters; the whole tuple `u` has `n+t` slots. -/
theorem full_card_large [DecidableEq F] {n t : ℕ} (A : Finset F) (u : Fin (n+t) → F)
    (hm : A.card = n+t) (ht : 2 ≤ t) (hn : 3*t < n) (hp : (n-1)*t+1 < ringChar F)
    (hcap : ∀ x, (univ.filter fun y => u x = u y).card ≤ t) :
    min (ringChar F) (n*t+1) ≤ (sums A u).card := by
  classical
  obtain ⟨k,B,σ,hd,hcov,hlegal,_,hgood⟩ := Packing.exists_packing u (Fintype.card_fin _) ht hn hp hcap
  let q := (partitionEquiv B hd hcov).trans σ
  let y : Fin (n+t) ≃ A := (A.equivFinOfCardEq hm).symm
  let v : Fin (n+t) ↪ F := y.toEmbedding.trans (Function.Embedding.subtype _)
  let C (i : Fin k) := (B i).map v
  let a (i : Fin k) (j : Fin (B i).card) := u (q ⟨i,j⟩)
  let D (i : Fin k) := Packing.internalCount u (B i) σ
  have hu (i : Fin k) : Lowest.unlike (a i) = D i := unlike_eq_internalCount (B i) (B i).equivFin.symm u σ
  have hall : n+t ≤ ringChar F := by
    have hh := Nat.mul_le_mul_left (n-1) ht
    omega
  have hi (i : Fin k) : D i + 1 ≤ (sums (C i) (a i)).card := by
    have hlt : D i < ringChar F := (Packing.internalCount_le_capacity u (B i) σ).trans_lt (hlegal i).2
    have hsize : (B i).card ≤ ringChar F := (card_le_univ _).trans (by simpa using hall)
    rw [← hu i]
    exact block_subcritical (C i) (a i) (by simp [C]) (.inr ⟨(hu i).trans_lt hlt,hsize⟩)
  have hcd := field_cauchy_davenport_blocks_posChar (F := F) (p := ringChar F)
    (by omega) univ (fun i => sums (C i) (a i)) D (fun i _ => hi i)
  have hsub (i : Fin k) : C i ⊆ A := by
    intro b hb
    obtain ⟨x,_,rfl⟩ := mem_map.mp hb
    exact (y x).prop
  have hdis : Pairwise fun i j => Disjoint (C i) (C j) := fun _ _ hij => (disjoint_map v).mpr (hd hij)
  exact (min_le_min_left _ (Nat.add_le_add_right hgood 1)).trans (hcd.trans
    (card_le_card (independent_blocks_subset q A u C hsub hdis)))

/-- Section 6 on the original (unpadded) input: a lower bound on the cardinality
of the actual restricted weighted sumset, with saturation at the characteristic. -/
theorem sums_card_large [DecidableEq F] {n t : ℕ} (A : Finset F) (w : Fin n → F)
    (hw : ∀ i, w i ≠ 0) (hm : A.card = n+t) (ht : 2 ≤ t) (hn : 3*t < n)
    (hp : (n-1)*t+1 < ringChar F) (hcap : ∀ x : F, (univ.filter fun j => x = w j).card ≤ t) :
    min (ringChar F) (n*t+1) ≤ (sums A w).card :=
  (full_card_large A (Fin.append w (fun _ : Fin t => 0)) hm ht hn hp (padded_cap w hw hcap)).trans
    (card_le_card (sums_append_subset A w))

/-- Conjecture 1.1's `Bound` in the large-arity regime of Section 6. -/
theorem bound_large [DecidableEq F] {n t : ℕ} (A : Finset F) (w : Fin n → F)
    (hw : ∀ i, w i ≠ 0) (hm : A.card = n+t) (ht : 2 ≤ t) (hn : 3*t < n)
    (hp : (n-1)*t+1 < ringChar F) (hcap : ∀ x : F, (univ.filter fun j => x = w j).card ≤ t) :
    Bound A w := by
  have hs := sums_card_large A w hw hm ht hn hp hcap
  have h₁ := lower_le_size A w
  rw [hm,Nat.cast_add,add_sub_cancel_left] at h₁
  have h₂ := lower_le_char A w (by omega)
  have h₃ := penalty_nonneg w
  apply (le_min (le_trans h₂ (by omega : (ringChar F : ℤ) - penalty w ≤ ringChar F)) h₁).trans
  exact_mod_cast hs

end
end SunWeightedEH.Large
#print axioms SunWeightedEH.Large.unlike_eq_internalCount
#print axioms SunWeightedEH.Large.independent_blocks_subset

#print axioms SunWeightedEH.Large.sums_card_large
#print axioms SunWeightedEH.Large.bound_large
