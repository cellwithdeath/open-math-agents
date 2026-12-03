# Sun–Zhao: Lean verification of Conjecture 1.1

**Target:** Zhi-Wei Sun’s conjecture as stated by Zhi-Wei Sun and Li-Lu Zhao, *Linear extension of the Erdős–Heilbronn conjecture*, arXiv:0810.0467v7, printed page 3, (1.1); also Graz 2016, slide 6. `SunWeightedEH.conjecture11_explicit` exposes the set of actual values; `SunWeightedEH.conjecture11` proves the universe-polymorphic packaged version. `Conjecture11` (capital C) is only the definition of the proposition.

## Reading the statement

* `F` is an arbitrary field, not necessarily finite, ordered, or prime. `n` is any positive natural number; `A` is a finite subset and need not have at least `n` elements. 
* `w : Fin n → F` and `∀ i, w i ≠ 0`: no injectivity hypothesis on weights. It is the input selection `x` that must be injective. Cardinality is counted after taking the image into `F`.
* If `ringChar F = 0`, the cap is absent. Otherwise the cap is `ringChar F - penalty w`. The exclusion `ringChar F ≠ n+1` imposes no restriction in characteristic zero; it is the stated exclusion in positive characteristic. At arity two `penalty_two` identifies the penalty with the indicator of `w 0 + w 1 = 0`. In all other arities it vanishes.
* `n*(|A|-n)+1` uses signed integer subtraction. Truncated natural subtraction before this multiplication would give an erroneous claim for small input sets.

## Proof map

| Files (in this directory) | What they establish |
|---|---|
| `Statement`, `Opposite`, `Two`, `Binary`, `Three` | Restricted sumset, cases of small cardinality, fixation/padding, one, two, three slots; `Three` also supplies a general falling-factorial determinant test. |
| `Coefficient`, `Lowest`, `Subcritical` | Nonzero translated Vandermonde coefficient forces a large sumset on every grid; the lowest component proves the subcritical block bound and the entire characteristic-zero case. |
| `External`, `Packing`, `Large` | Field Cauchy–Davenport, counting averaged over actual permutations, and gluing independent disjoint blocks for the large-arity branch. |
| `Core`, `Exchange`, `SupportBridge`, `Central` | Select and shrink a core, repair missing degrees with a spare slot, specialize after extracting the equal-weight factors, extend the core permutations to the complete original sumset. |
| `Wide` | Constructs falling-factorial determinant witnesses in the wide-input regime, including the characteristic cap; does not assume a published theorem as an axiom. |
| `Boundary`, `Quartets`, `Balanced` | Nonconstant permutation blocks, majority and balanced cases, including the special padded case when input cardinality equals characteristic. |
| `Reduction`, `Heavy`, `Induction`, `Assembly`, `Main` | Induction on arity; translate a heavy label, control the binary penalty, join the branches, then state the conclusion with all original quantifiers. |

The Lean proof is a proof of the conjecture statement; not every sentence of the candidate manuscript is modeled literally, and some branches have independent proofs. Kernel verification does not certify novelty, priority, peer review, or prize eligibility.
