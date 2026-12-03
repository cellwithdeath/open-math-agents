import SunWeightedEH.Boundary
import SunWeightedEH.Quartets
import SunWeightedEH.Three
import SunWeightedEH.Large
import Mathlib.Tactic.FinCases

/-! # Balanced permutation blocks (Section 1)
Unlike-weight pairs cover the slots with at most one singleton left. Combining two
pairs creates a quartet of gain four away from characteristics 2, 3 and 5.
-/
namespace SunWeightedEH.Balanced
open Finset
open scoped Pointwise
noncomputable section
variable {I W F : Type*} [DecidableEq I] [Field F]

/-- A decomposition into disjoint unlike-weight pairs and at most one singleton. -/
inductive Paired (w : I → W) : Finset I → Prop
  | empty : Paired w ∅
  | single (i : I) : Paired w {i}
  | pair {s : Finset I} (i j : I) (hi : i ∉ s) (hj : j ∉ s) (h : w i ≠ w j)
      (rest : Paired w s) : Paired w (insert i (insert j s))

private def fiber [DecidableEq W] (s : Finset I) (w : I → W) (c : W) := s.filter (fun i => w i=c)

/-- Sharp pairing criterion: every label occurs at most `ceil(|s|/2)` times. -/
theorem pairing [DecidableEq W] (s : Finset I) (w : I → W)
    (hcap : ∀ c, 2*(s.filter (fun i => w i=c)).card ≤ s.card+1) : Paired w s := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases h0 : s=∅
    · subst s; exact .empty
    by_cases h1 : s.card=1
    · obtain ⟨a,rfl⟩ := card_eq_one.mp h1; exact .single a
    have hm : 2 ≤ s.card := by have hp := card_pos.mpr (nonempty_iff_ne_empty.mpr h0); omega
    let f := fun c => fiber s w c
    obtain ⟨a,ha,hmax⟩ := exists_max_image s (fun i => (f (w i)).card) (nonempty_iff_ne_empty.mpr h0)
    let o := s.filter (fun i => w i ≠ w a)
    have ho : o.Nonempty := by
      apply card_pos.mp
      have eq := card_filter_add_card_filter_not (s:=s) (fun i => w i = w a)
      have e := hcap (w a); change _ + o.card = _ at eq; omega
    obtain ⟨b,hb,hmax'⟩ := exists_max_image o (fun i => (f (w i)).card) ho
    have hb' := (mem_filter.mp hb).1
    have hab := (mem_filter.mp hb).2.symm
    have hab' : a ≠ b := fun h => hab (congrArg w h)
    let r := (s.erase a).erase b
    have ar : a ∉ r := by simp [r]
    have br : b ∉ r := by simp [r]
    have er : insert a (insert b r) = s := by
      rw [show insert b r = s.erase a from insert_erase (mem_erase.mpr ⟨hab'.symm,hb'⟩),insert_erase ha]
    have size : r.card+2=s.card := by rw [← er]; simp [ar,br,hab']
    have sub : r ⊆ s := (erase_subset ..).trans (erase_subset ..)
    rw [← er]; apply Paired.pair _ _ ar br hab
    apply ih r (lt_of_le_of_ne sub (fun H => by rw [H] at size; omega))
    intro c
    have E : (f c).card = (r.filter (fun i => w i=c)).card + (if w a=c then 1 else 0) +
        (if w b=c then 1 else 0) := by
      change (s.filter _).card = _; rw [← er]; by_cases ha' : w a=c <;> by_cases hb'' : w b=c <;>
        simp [filter_insert,ha',hb'',hab',ar,br]
    have cap : 2*(f c).card ≤ s.card+1 := hcap c
    by_cases hac : w a = c
    · rw [if_pos hac] at E; split at E <;> omega
    by_cases hbc : w b = c
    · rw [if_pos hbc,if_neg hac] at E; omega
    rw [if_neg hac,if_neg hbc,add_zero,add_zero] at E
    by_cases hc : (f c).Nonempty
    · obtain ⟨j,hj⟩ := hc
      have hjs := (mem_filter.mp hj).1
      have hjw := (mem_filter.mp hj).2
      have hB := hmax' j (mem_filter.mpr ⟨hjs,by rwa [hjw,ne_comm]⟩)
      rw [hjw] at hB
      have hA := hmax b hb'
      have dis {v z : W} (hz : v≠z) : Disjoint (f v) (f z) := disjoint_left.mpr (by
        intro i hi hi'; exact hz ((mem_filter.mp hi).2.symm.trans (mem_filter.mp hi').2))
      have H := card_le_card (show (f (w a) ∪ f (w b)) ∪ f c ⊆ s from
        union_subset (union_subset (filter_subset ..) (filter_subset ..)) (filter_subset ..))
      rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨dis hac,dis hbc⟩),
        card_union_of_disjoint (dis hab)] at H
      omega
    · have hh := not_nonempty_iff_eq_empty.mp hc; rw [hh,card_empty] at E; omega

/-- Permutation values on the named block of slots, with the same slots as input indices. -/
def values (w y : I → F) (s : Finset I) : Finset F :=
  Boundary.permSums (fun i : s => w i) (fun i : s => y i)

omit [DecidableEq I] in
private lemma nonempty_values (w y : I → F) (s : Finset I) : (values w y s).Nonempty :=
  by
    classical
    unfold values Boundary.permSums
    exact ⟨_,mem_image.mpr ⟨Equiv.refl s, by simp,rfl⟩⟩

open scoped Classical in
/-- The two chosen block permutations glue to an actual permutation on the union. -/
private lemma combine (w y : I → F) (s t : Finset I) (hst : Disjoint s t) :
    values w y s + values w y t ⊆ values w y (s∪t) := by
  classical
  rw [← disjUnion_eq_union s t hst]
  intro z hz
  obtain ⟨x,hx,v,hv,rfl⟩ := mem_add.mp hz
  unfold values Boundary.permSums at hx hv ⊢
  obtain ⟨σ,-,rfl⟩ := mem_image.mp hx
  obtain ⟨τ,-,rfl⟩ := mem_image.mp hv
  let E := Equiv.Finset.disjUnionEquiv s t hst
  let π := (E.symm.trans (Equiv.sumCongr σ τ)).trans E
  apply mem_image.mpr; refine ⟨π,by simp,?_⟩
  rw [← Equiv.sum_comp E (fun a => w a.val * y (π a).val),Fintype.sum_sum_type]
  simp [π,E]

def goalSize (p l : ℕ) : ℕ :=
  if p=0 then l else min p (l - (if l=p ∧ (p=3 ∨ p=5) then 1 else 0))

private lemma goal_base {p l : ℕ} (h : l≤1) : goalSize p l ≤ 1 := by
  unfold goalSize; split_ifs <;> omega

private lemma goal_step {p l x y : ℕ} (h2 : p=3 ∨ p=5 ∨ 7≤p) (hQ : (if p=3 then 3 else if p=5 then 4 else 5) ≤ x)
    (hy : goalSize p l ≤ y) (hy' : 0<y) : goalSize p (l+4) ≤ min p (x+y-1) := by
  unfold goalSize at *; split_ifs at * <;> omega

omit [DecidableEq I] in
private lemma pair_values (w : I → F) (y : I ↪ F) (s : Finset I) {a b : I}
    (ha : a ∈ s) (hb : b ∈ s) (hab : w a ≠ w b) : 2 ≤ (values w y s).card := by
  classical
  let v := (Function.Embedding.subtype (· ∈ s)).trans y
  have H := Boundary.one_minor (fun i : s => w i) v (w a) ⟨b,hb⟩ hab.symm
  have HH : 0 < (univ.filter (fun i : s => w i = w a)).card :=
    card_pos.mpr ⟨⟨a,ha⟩,by simp⟩
  change _ + 1 ≤ (values w y s).card at H
  omega

private lemma trio_values (w : I → F) (y : I ↪ F) {a b c : I}
    (ab : a≠b) (ac : a≠c) (bc : b≠c) (hab : w a≠w b) (hp : 5 ≤ ringChar F) :
    3 ≤ (values w y {a,b,c}).card := by
  classical
  let s : Finset I := {a,b,c}
  let f : Fin 3 → s := ![⟨a,by simp [s]⟩,⟨b,by simp [s]⟩,⟨c,by simp [s]⟩]
  have hf : Function.Injective f := by
    intro i j h; have h' := congrArg Subtype.val h
    fin_cases i <;> fin_cases j <;> simp_all [f]
  exact Quartets.triple (fun i : s => w i) ((Function.Embedding.subtype _).trans y)
    ⟨f,hf⟩ ⟨0,1,hab⟩ (.inr (by omega))

private lemma four_values (w : I → F) (y : I ↪ F) {a b c d : I}
    (habe : a ≠ b) (hac : a≠c) (had : a≠d) (hbc : b≠c) (hbd : b≠d) (hcde : c≠d)
    (hab : w a≠w b) (hcd : w c≠w d) (hp : ringChar F=3 ∨ ringChar F=5 ∨ 7 ≤ ringChar F) :
    (if ringChar F=3 then 3 else if ringChar F=5 then 4 else 5) ≤ (values w y {a,b,c,d}).card := by
  classical
  let s : Finset I := {a,b,c,d}
  by_cases h3 : ringChar F=3
  · rw [if_pos h3]
    have dis : Disjoint ({a,b}:Finset I) {c,d} := by simp [hac.symm,had.symm,hbc.symm,hbd.symm]
    have Ha := pair_values w y {a,b} (by simp) (by simp) hab
    have Hb := pair_values w y {c,d} (by simp) (by simp) hcd
    have H := field_cauchy_davenport_posChar (p:=ringChar F) (by omega)
      (nonempty_values w y {a,b}) (nonempty_values w y {c,d})
    have HH := card_le_card (combine w y _ _ dis)
    simp only [insert_union, singleton_union] at HH
    omega
  · rw [if_neg h3]
    let f : Fin 4 → s := ![⟨a,by simp [s]⟩,⟨b,by simp [s]⟩,⟨c,by simp [s]⟩,⟨d,by simp [s]⟩]
    have hf : Function.Injective f := by
      intro i j h; have h' := congrArg Subtype.val h
      fin_cases i <;> fin_cases j <;> simp_all [f]
    exact Quartets.quartet (fun i : s => w i) ((Function.Embedding.subtype _).trans y)
      ⟨f,hf⟩ hab hcd (by omega)

/-- Fold a pair decomposition in groups of two pairs, keeping track of the small
exceptional cardinalities in characteristics three and five. -/
theorem paired_gain (w : I → F) (y : I ↪ F) {s : Finset I} (hs : Paired w s)
    (hp : ringChar F=3 ∨ ringChar F=5 ∨ 7 ≤ ringChar F) :
    goalSize (ringChar F) s.card ≤ (values w y s).card := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    cases hs with
    | empty => exact (goal_base (by simp)).trans (card_pos.mpr (nonempty_values ..))
    | single => exact (goal_base (by simp)).trans (card_pos.mpr (nonempty_values ..))
    | @pair s a b ha hb hab rest =>
      have ab : a≠b := fun h => hab (congrArg w h)
      cases rest with
      | empty =>
        have H := pair_values w y {a,b} (by simp) (by simp) hab
        simp only [insert_empty_eq]; rw [card_pair ab]; exact le_trans (by unfold goalSize; split_ifs <;> omega) H
      | single c =>
        have ac : a≠c := by simpa using ha
        have bc : b≠c := by simpa using hb
        have size : ({a,b,c}:Finset I).card=3 := by simp [ab,ac,bc]
        rw [size]
        by_cases h3 : ringChar F=3
        · have H := pair_values w y {a,b,c} (by simp) (by simp) hab
          exact le_trans (by simp [goalSize,h3]) H
        · exact (show goalSize (ringChar F) 3 ≤ 3 by unfold goalSize; split_ifs <;> omega).trans
            (trio_values w y ab ac bc hab (by omega))
      | @pair r c d hc hd hcd hr =>
        have cd : c≠d := fun h => hcd (congrArg w h)
        simp only [mem_insert,not_or] at ha hb
        let Q : Finset I := {a,b,c,d}
        have dis : Disjoint Q r := by simpa [Q] using
          (show a∉r ∧ b∉r ∧ c∉r ∧ d∉r from ⟨ha.2.2,hb.2.2,hc,hd⟩)
        have Hq := four_values w y ab ha.1 ha.2.1 hb.1 hb.2.1 cd hab hcd hp
        have eq : Q∪r=insert a (insert b (insert c (insert d r))) := by simp [Q]
        have size : Q.card=4 := by simp [Q,ab,ha.1,ha.2.1,hb.1,hb.2.1,cd]
        have size' : (Q∪r).card=r.card+4 := by rw [card_union_of_disjoint dis,size,Nat.add_comm]
        have hsub : r ⊂ insert a (insert b (insert c (insert d r))) := by
          rw [← eq]; exact lt_of_le_of_ne (subset_union_right) (fun H => by rw [← H] at size'; omega)
        have Hrest := ih r hsub hr
        have H := field_cauchy_davenport_posChar (p:=ringChar F) (by omega)
          (nonempty_values w y Q) (nonempty_values w y r)
        have HH := card_le_card (combine w y _ _ dis)
        rw [← eq,size']
        exact (goal_step hp Hq Hrest (card_pos.mpr (nonempty_values ..))).trans (H.trans HH)

omit [DecidableEq I] in
private lemma univ_values_subset [Fintype I] (w y : I → F) : values w y univ ⊆ Boundary.permSums w y := by
  classical
  let E : (univ : Finset I) ≃ I := ⟨Subtype.val,(fun i => ⟨i,mem_univ i⟩),fun _ => rfl,fun _ => rfl⟩
  intro z hz
  unfold values Boundary.permSums at hz
  obtain ⟨σ,-,rfl⟩ := mem_image.mp hz
  unfold Boundary.permSums
  let τ := (E.symm.trans σ).trans E
  refine mem_image.mpr ⟨τ,by simp,?_⟩
  rw [← Equiv.sum_comp E (fun i => w i * y (τ i))]
  simp [τ,E]

open scoped Classical in
/-- The balanced boundary branch of §1, directly in the project's `Bound` interface. -/
theorem bound_balanced {n t : ℕ} (A : Finset F) (w : Fin n → F) (hw : ∀ i, w i ≠ 0)
    (hn : 3 ≤ n) (ht : 0 < t) (hm : A.card = n+t)
    (hcap : ∀ c : F, 2*(univ.filter (fun i : Fin n ⊕ Fin t => Sum.elim w (fun _ => 0) i = c)).card ≤ n+t+1)
    (heq : ringChar F ≠ n+1) (hboundary : t=1 ∨ (0 < ringChar F ∧ ringChar F ≤ A.card)) : Bound A w := by
  classical
  by_cases hn3 : n=3
  · subst n; exact bound_three A w hw
  by_cases h0 : ringChar F=0
  · exact bound_char_zero A w hw h0
  by_cases h2 : ringChar F=2
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n≠0)
    exact bound_char_two A w hw h2
  have hp : ringChar F=3 ∨ ringChar F=5 ∨ 7≤ringChar F := by
    have hprime := (CharP.char_is_prime_or_zero F (ringChar F)).resolve_right h0
    by_contra! H
    have he : ringChar F=1 ∨ ringChar F=4 ∨ ringChar F=6 := by omega
    rcases he with h|h|h <;> rw [h] at hprime
    · exact (by decide : ¬ Nat.Prime 1) hprime
    · exact (by decide : ¬ Nat.Prime 4) hprime
    · exact (by decide : ¬ Nat.Prime 6) hprime
  let u := Sum.elim w (fun _ : Fin t => (0 : F))
  let b : (Fin n ⊕ Fin t) ≃ A := Fintype.equivOfCardEq (by simp [hm])
  let y := b.toEmbedding.trans (Function.Embedding.subtype (· ∈ A))
  have H := paired_gain u y (pairing univ u (by simpa using hcap)) hp
  have H' := card_le_card (univ_values_subset u y)
  rw [show Boundary.permSums u y = sums A w from Boundary.permSums_pad_eq A w b] at H'
  have Hsum := H.trans H'
  have hne : ¬ (n+t=ringChar F ∧ (ringChar F=3 ∨ ringChar F=5)) := by omega
  simp only [card_univ,Fintype.card_sum,Fintype.card_fin,goalSize,if_neg hne,if_neg h0,Nat.sub_zero] at Hsum
  have hsize := lower_le_size A w
  have hchar := lower_le_char A w h0
  have hpen := penalty_nonneg w
  unfold Bound
  rcases hboundary with rfl|h
  · have hs : lower A w ≤ (A.card:ℤ) := by rw [hm] at hsize ⊢; push_cast at hsize ⊢; linarith
    omega
  · omega

#print axioms pairing
#print axioms paired_gain
#print axioms bound_balanced
end
end SunWeightedEH.Balanced
