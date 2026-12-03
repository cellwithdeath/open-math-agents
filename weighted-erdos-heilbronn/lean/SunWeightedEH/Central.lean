import SunWeightedEH.SupportBridge
import SunWeightedEH.Coefficient
import SunWeightedEH.Statement
import SunWeightedEH.Core
import SunWeightedEH.Exchange

/-! # Central branch: a genuine selected core with a degree witness

`Core.central_core` produces the starting/terminal slots. On the monochromatic branch
`Core.uniform_certificate` suffices; otherwise use `Exchange.terminal_exchange` and
preserve the spare-slot bookkeeping. -/
namespace SunWeightedEH.Central
open Multiset Core
open scoped BigOperators
variable {F : Type*} [Field F] [DecidableEq F]

omit [Field F] in
/-- Identification with the literal nodup-pair count used in the exchange lemma. -/
theorem paddedPairs_eq_exchange (s : Multiset F) (t : ℕ) :
    paddedPairs t s = Exchange.corePairs t s := by
  change t*s.card + unlikePairs s = t*s.card + (s.powersetCard 2).countP Multiset.Nodup
  rw [unlikePairs_eq_powersetCard]

/-- Glue the two genuine terminal cases of §4 to §5. The returned core and a remaining
spare are actual occurrences from `S`, even if the exchange inserted a repeated label. -/
theorem central_support (S : Multiset F) {n t d : ℕ} (hN : S.card = n) (ht : 2 ≤ t)
    (hn : t+2 ≤ n) (hcentral : n ≤ 3*t) (hcap : ∀ u, S.count u ≤ t) (hd : d ≤ n*t)
    (hs : ∀ u ∈ S, u ≠ 0) (hc : ringChar F = 0 ∨ n < ringChar F) :
    ∃ w z, w ::ₘ z ≤ S ∧ z.card ≤ 2*t ∧ d ≤ Exchange.corePairs t z ∧
      Exchange.Reachable (Exchange.poly z) t (Exchange.corePairs t z-d) := by
  obtain ⟨v, _, z, _, _, _, _, _, _, hvz, hk, ha, hD, hm | hr⟩ :=
    central_core S hN ht hn hcentral hcap hd
  all_goals
    have hzS := (le_cons_self z v).trans hvz
    have hz : ∀ u ∈ z, u ≠ 0 := fun u hu => hs u (subset_of_le hzS hu)
    have hkS := card_le_card hzS
    have hp : ringChar F = 0 ∨ z.card < ringChar F := by omega
    rw [paddedPairs_eq_exchange] at hD
  · refine ⟨v, z, hvz, hk, hD, ?_⟩
    rw [← paddedPairs_eq_exchange]
    exact uniform_certificate z t d hm hz hp
  · have hv : v ≠ 0 := hs v (subset_of_le hvz (mem_cons_self ..))
    have hcapz (u : F) (_ : u ∈ z) := (count_le_of_le u hzS).trans (hcap u)
    have hspare := (count_le_of_le v hvz).trans (hcap v)
    rw [count_cons_self] at hspare
    rw [paddedPairs_eq_exchange] at hr
    obtain ⟨z', hsel, hD', hreach⟩ := Exchange.terminal_exchange z v t d ht hk hp hz hv ha
      hcapz (by omega) hD hr
    rcases hsel with rfl | ⟨u, g, rfl, rfl⟩
    · exact ⟨v, _, hvz, hk, hD', hreach⟩
    · exact ⟨u, v ::ₘ g, (cons_swap u v g) ▸ hvz, by simpa using hk, hD', hreach⟩

/-- The central range supplies a nonzero coefficient of the *specialized independent*
product, at exactly the required deficit after any exchange. This is not yet the
Vandermonde coefficient or the cardinality conclusion of Conjecture 1.1. -/
theorem central_coefficient (S : Multiset F) {n t d : ℕ} (hN : S.card = n) (ht : 2 ≤ t)
    (hn : t+2 ≤ n) (hcentral : n ≤ 3*t) (hcap : ∀ u, S.count u ≤ t) (hd : d ≤ n*t)
    (hs : ∀ u ∈ S, u ≠ 0) (hc : ringChar F = 0 ∨ n < ringChar F) :
    ∃ w z, w ::ₘ z ≤ S ∧ z.card ≤ 2*t ∧ d ≤ Exchange.corePairs t z ∧
      ∃ b : Fin t →₀ ℕ, (∑ i, b i) = Exchange.corePairs t z-d ∧
        (Exchange.independentProduct (Exchange.poly z) t).coeff b ≠ 0 := by
  obtain ⟨w,z,hw,hk,hD,hr⟩ := central_support S hN ht hn hcentral hcap hd hs hc
  exact ⟨w,z,hw,hk,hD,hr.exists_coefficient⟩


/-- Realize the selected reciprocal labels as actual original nonzero weight occurrences.
The deficit uses the number of unlike pairs in the true zero-padded original core. -/
theorem central_original (W : Multiset F) {n t d : ℕ} (hN : W.card = n) (ht : 2 ≤ t)
    (hn : t+2 ≤ n) (hcentral : n ≤ 3*t) (hcap : ∀ u, W.count u ≤ t) (hd : d ≤ n*t)
    (hs : ∀ u ∈ W, u ≠ 0) (hc : ringChar F = 0 ∨ n < ringChar F) :
    ∃ v z, v ::ₘ z ≤ W ∧ z.card ≤ 2*t ∧ d ≤ Exchange.unequalPairs (replicate t (0 : F) + z) ∧
      Exchange.Reachable (Exchange.poly (z.map fun u => -(u⁻¹))) t
        (Exchange.unequalPairs (replicate t (0 : F) + z)-d) := by
  let ρ := fun x : F => -(x⁻¹)
  have hi : Function.Involutive ρ := by intro u; simp [ρ]
  have hmap (l : Multiset F) : (l.map ρ).map ρ = l := by
    rw [map_map, show ρ ∘ ρ = id from funext hi, map_id]
  have hcap' (u : F) : (W.map ρ).count u ≤ t := by
    simpa only [← count_map_eq_count' ρ W hi.injective (ρ u), hi u] using hcap (ρ u)
  have hs' : ∀ u ∈ W.map ρ, u ≠ 0 := by
    intro u hu; obtain ⟨v,hv,rfl⟩ := mem_map.mp hu; simpa [ρ] using hs v hv
  obtain ⟨v,z,hv,hk,hD,hR⟩ := central_support (W.map ρ) (by simpa) ht hn hcentral hcap' hd hs' hc
  have hsub : ρ v ::ₘ z.map ρ ≤ W := by simpa only [map_cons,hmap] using (map_le_map (f := ρ) hv)
  have hnon : (0 : F) ∉ z.map ρ := fun h => hs 0 (subset_of_le ((le_cons_self _ _).trans hsub) h) rfl
  have hcount := Exchange.corePairs_reciprocals t (z.map ρ) hnon
  change Exchange.corePairs t ((z.map ρ).map ρ) = _ at hcount
  rw [hmap] at hcount
  refine ⟨ρ v,z.map ρ,hsub,by simpa using hk,hcount ▸ hD,?_⟩
  change Exchange.Reachable (Exchange.poly ((z.map ρ).map ρ)) _ _
  rw [hmap, ← hcount]; exact hR

/-- Enumerate the actual selected slots (rather than distinct labels). The multiset in the
polynomial is definitionally `SupportBridge.reciprocals w`. -/
theorem central_indexed (W : Multiset F) {n t d : ℕ} (hN : W.card = n) (ht : 2 ≤ t)
    (hn : t+2 ≤ n) (hcentral : n ≤ 3*t) (hcap : ∀ u, W.count u ≤ t) (hd : d ≤ n*t)
    (hs : ∀ u ∈ W, u ≠ 0) (hc : ringChar F = 0 ∨ n < ringChar F) :
    ∃ (k : ℕ) (w : Fin k → F) (v : F), v ::ₘ (Finset.univ.val.map w) ≤ W ∧ k ≤ 2*t ∧
      (∀ i, w i ≠ 0) ∧ d ≤ Exchange.unequalPairs (replicate t (0 : F) + Finset.univ.val.map w) ∧
      Exchange.Reachable (Exchange.poly (Finset.univ.val.map fun j => -(w j)⁻¹)) t
        (Exchange.unequalPairs (replicate t (0 : F) + Finset.univ.val.map w)-d) := by
  obtain ⟨v,z,hv,hk,hD,hR⟩ := central_original W hN ht hn hcentral hcap hd hs hc
  let w := z.toList.get
  have hw : Finset.univ.val.map w = z := by
    rw [Fin.univ_val_map]; change (↑(List.ofFn z.toList.get) : Multiset F) = z
    rw [List.ofFn_get, Multiset.coe_toList]
  have hw' : (Finset.univ.val.map fun j => -(w j)⁻¹) = z.map (fun u => -(u⁻¹)) := by
    conv_rhs => rw [← hw, map_map]
    rfl
  refine ⟨z.toList.length, w, v, by rwa [hw], by simpa using hk, ?_, by rwa [hw], ?_⟩
  · intro i; exact hs _ (subset_of_le ((le_cons_self z v).trans hv) (mem_toList.mp (List.get_mem ..)))
  · rw [hw,hw']; exact hR

private theorem countFib {K α : Type*} [Fintype K] [DecidableEq α] (f : K → α) (a : α) :
    Fintype.card {i // f i = a} = (Finset.univ.val.map f).count a := by
  rw [Fintype.card_subtype, count_map]; change _ = (Finset.univ.filter (fun i => a = f i)).card
  simp [eq_comm]

/-- Any submultiset of the labels can be implemented by an injection of slots respecting
those labels. Build the injection separately on each fibre (duplicates remain distinct). -/
theorem slots_embedding {I J α : Type*} [Fintype I] [Fintype J] (u : I → α) (w : J → α)
    (hle : Finset.univ.val.map u ≤ Finset.univ.val.map w) :
    ∃ e : I ↪ J, ∀ i, w (e i) = u i := by
  classical
  have hem (a : α) : Nonempty ({i // u i = a} ↪ {j // w j = a}) := by
    apply Function.Embedding.nonempty_of_card_le
    calc
      _ = _ := countFib u a
      _ ≤ _ := count_le_of_le a hle
      _ = _ := (countFib w a).symm
  let g (a : α) := (hem a).some
  let e := (Equiv.sigmaFiberEquiv u).symm.toEmbedding.trans
    (((Function.Embedding.refl α).sigmaMap g).trans (Equiv.sigmaFiberEquiv w).toEmbedding)
  exact ⟨e, fun i => (g (u i) ⟨i,rfl⟩).property⟩

omit [DecidableEq F] in
open Finset in
/-- Extending a permutation by the identity on the unused slots embeds the core outputs,
up to one fixed additive translation, in the full permutation outputs. -/
theorem permOutputs_minor {h m : ℕ} (v : Fin h → F) (w y : Fin m → F)
    (e : Fin h ↪ Fin m) (he : ∀ i, w (e i) = v i) :
    (Coefficient.permOutputs v (y ∘ e)).card ≤ (Coefficient.permOutputs w y).card := by
  classical
  let T := univ.map e
  let C := ∑ j ∈ Tᶜ, w j * y j
  have inc : (Coefficient.permOutputs v (y ∘ e)).image (· + C) ⊆ Coefficient.permOutputs w y := by
    intro z hz
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hz
    obtain ⟨σ,_,rfl⟩ := mem_image.mp hb
    refine mem_image.mpr ⟨σ.viaFintypeEmbedding e,mem_univ _,?_⟩
    rw [← sum_add_sum_compl T (fun j => w j * y (σ.viaFintypeEmbedding e j))]
    congr 1
    · simp [T, sum_map, Equiv.Perm.viaFintypeEmbedding_apply_image, he]
    · apply sum_congr rfl; intro i hi
      have hnr : i ∉ Set.range e := by simpa [T] using hi
      rw [Equiv.Perm.viaFintypeEmbedding_apply_notMem_range _ _ hnr]
  have h := Finset.card_le_card inc
  rwa [card_image_of_injective _ (add_left_injective C)] at h

open Finset SupportBridge

/-- A single core selected from the *original* weights works against every injective
labelling of its inputs, by the §3 support bridge. -/
theorem central_perm_core (W : Multiset F) {n t d : ℕ} (hN : W.card = n) (ht : 2 ≤ t)
    (hn : t+2 ≤ n) (hcentral : n ≤ 3*t) (hcap : ∀ u, W.count u ≤ t) (hd : d ≤ n*t)
    (hs : ∀ u ∈ W, u ≠ 0) (hc : ringChar F = 0 ∨ (d < ringChar F ∧ t+n ≤ ringChar F)) :
    ∃ (k : ℕ) (w : Fin k → F) (v : F), v ::ₘ bag w ≤ W ∧ k ≤ 2*t ∧
      ∀ y : Fin (t+k) → F, Function.Injective y → d+1 ≤ (Coefficient.permOutputs (padded t w) y).card := by
  obtain ⟨k,w,v,hv,hk,hw,hD,hR⟩ := central_indexed W hN ht hn hcentral hcap hd hs (by omega)
  have hks := Multiset.card_le_card ((le_cons_self _ _).trans hv)
  have hkn : k ≤ n := by simpa [hN] using hks
  have hzero : 0 ∉ bag w := by simp [bag, List.mem_ofFn,hw]
  have hρ : reciprocals w = (bag w).map (fun u => -(u⁻¹)) := by
    unfold reciprocals bag; rw [Multiset.map_map]; rfl
  have hcount : Core.paddedPairs t (reciprocals w) = Exchange.unequalPairs (replicate t (0 : F) + bag w) := by
    rw [paddedPairs_eq_exchange, hρ]; exact Exchange.corePairs_reciprocals t _ hzero
  refine ⟨k,w,v,hv,hk, fun y hy => permOutputs_of_reachable t w hw y hy d (hcount.symm ▸ hD) (by omega) ?_⟩
  rw [hcount]; exact hR

omit [DecidableEq F] in
private theorem bag_padded (t : ℕ) {k : ℕ} (w : Fin k → F) :
    bag (padded t w) = replicate t (0 : F) + bag w := by
  simp only [bag, padded, Fin.univ_val_map, List.ofFn_fin_append, List.ofFn_const]
  rfl

omit [DecidableEq F] in
/-- Padding by zero weights and permuting an enumeration of `A` yields actual restricted
sums. Its nonzero slots give an injection into `A`. -/
theorem permOutputs_padded_subset {t n : ℕ} (w : Fin n → F) (A : Finset F)
    (y : Fin (t+n) ≃ A) : Coefficient.permOutputs (padded t w) (fun i => (y i : F)) ⊆ sums A w := by
  classical
  intro z hz; obtain ⟨σ,_,rfl⟩ := mem_image.mp hz
  refine mem_sums.mpr ⟨(Fin.natAddEmb t).trans (σ.toEmbedding.trans y.toEmbedding),?_⟩
  rw [Fin.sum_univ_add]
  simp [padded, Fin.append_left, Fin.append_right]

/-- The central range of the manuscript gives the actual cardinality bound for the original
restricted sumset, not merely for a smaller block or an abstract degree. The saturation
cutoff is expressed by `d < ringChar F`; take `d = min (n*t) (ringChar F - 1)` in positive
characteristic. The cap is on the multiplicities of the actual nonzero weights. -/
theorem central_card {n t d : ℕ} (A : Finset F) (w : Fin n → F) (hA : A.card = t+n)
    (ht : 2 ≤ t) (hn : t+2 ≤ n) (hcentral : n ≤ 3*t) (hcap : ∀ u, (bag w).count u ≤ t)
    (hd : d ≤ n*t) (hs : ∀ j, w j ≠ 0) (hc : ringChar F = 0 ∨ (d < ringChar F ∧ t+n ≤ ringChar F)) :
    d+1 ≤ (sums A w).card := by
  classical
  have hN : (bag w).card = n := by simp [bag]
  have hnz : ∀ u ∈ bag w, u ≠ 0 := by
    intro u hu; obtain ⟨i,_,rfl⟩ := Multiset.mem_map.mp hu; exact hs i
  obtain ⟨k,g,v,hv,_,hcore⟩ := central_perm_core (bag w) hN ht hn hcentral hcap hd hnz hc
  have hsub : bag (padded t g) ≤ bag (padded t w) := by
    rw [bag_padded,bag_padded]; exact _root_.add_le_add_right ((le_cons_self _ _).trans hv) _
  obtain ⟨e,he⟩ := slots_embedding _ _ hsub
  let y := (finCongr hA.symm).trans A.equivFin.symm
  let f (j : Fin (t+n)) : F := y j
  have hfinj : Function.Injective f := Subtype.val_injective.comp y.injective
  exact (hcore (f ∘ e) (hfinj.comp e.injective)).trans
    ((permOutputs_minor _ _ f e he).trans (Finset.card_le_card (permOutputs_padded_subset w A y)))

/-- Central branch in Conjecture 1.1's public interface: arbitrary fields, the actual finite
input set, nonzero weights, and the cap stated as a cardinality of fibres of `w`. -/
theorem bound_central {n t : ℕ} (A : Finset F) (w : Fin n → F) (hw : ∀ i, w i ≠ 0)
    (hm : A.card = n+t) (ht : 2 ≤ t) (hn : t+2 ≤ n) (hcentral : n ≤ 3*t)
    (hp : A.card < ringChar F) (hcap : ∀ c : F, (univ.filter fun i => c = w i).card ≤ t) :
    Bound A w := by
  have hcap' (c : F) : (bag w).count c ≤ t := by rw [bag, Multiset.count_map]; exact hcap c
  have h := central_card (d := min (n*t) (ringChar F-1)) A w (by omega) ht hn hcentral hcap'
    (min_le_left ..) hw (Or.inr ⟨by omega,by omega⟩)
  have h' : min (ringChar F) (n*t+1) ≤ (sums A w).card := by omega
  have h₁ := lower_le_size A w
  rw [hm, Nat.cast_add, add_sub_cancel_left] at h₁
  have h₂ := lower_le_char A w (by omega)
  have h₃ := penalty_nonneg w
  apply (le_min (le_trans h₂ (by omega : (ringChar F : ℤ) - penalty w ≤ ringChar F)) h₁).trans
  exact_mod_cast h'

#print axioms bound_central
#print axioms central_perm_core
#print axioms central_card
#print axioms slots_embedding
#print axioms permOutputs_minor
#print axioms central_original
#print axioms central_indexed
#print axioms central_support
#print axioms central_coefficient

end SunWeightedEH.Central
