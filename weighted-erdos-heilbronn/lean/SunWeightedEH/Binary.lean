import SunWeightedEH.Opposite
import SunWeightedEH.Two

/-! # The complete arity-two case of Sun–Zhao Conjecture 1.1 -/
namespace SunWeightedEH
variable {F : Type*} [Field F]

/-- No exclusion of characteristic 3 is needed at arity two. -/
theorem bound_two (A : Finset F) (w : Fin 2 → F) (hw : ∀ i, w i ≠ 0) : Bound A w := by
  classical
  by_cases hop : w 0 + w 1 = 0
  · exact bound_two_opposite A w (hw 0) hop
  have heq : sums A w = Two.sums A (w 0) (w 1) := by
    ext z; rw [mem_sums, Two.mem_sums_embedding]
  have hn := Two.nonopposite A (hw 0) (hw 1) hop
  have hd : penalty w = 0 := by simp [penalty, Fin.sum_univ_two, hop]
  unfold Bound
  rw [heq]
  by_cases hp : ringChar F = 0 <;> simp [lower,hp,hd] at * <;> omega
end SunWeightedEH
#print axioms SunWeightedEH.bound_two
