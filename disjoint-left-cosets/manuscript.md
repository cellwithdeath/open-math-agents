# A counterexample to Sun’s conjecture on disjoint left cosets

**Ke Xiang (ALing)** · AI-assisted manuscript, 3 December 2026. See [contributions and disclosure](../README.md#贡献与声明).

**Theorem.** There is a group of order 12,960 and a family of 2,161 pairwise disjoint left cosets of subgroups in it for which every pair of subgroup indices has gcd **2,160**. This disproves Conjecture 1.2 of Zhi-Wei Sun, *Finite covers of groups by cosets or subgroups*, Internat. J. Math. 17 (2006), as restated by Sun in MathOverflow question 316709. It does not disprove the specialization to the integers. To the author’s knowledge, this is the first publicly documented counterexample to the general-group conjecture. This is a priority claim by the author, not a claim of minimality or a prize determination.

### The two small tables

Write P=A₅×C₃, Q=S₃×C₂ and K=P×Q. List even permutations of five letters in lexicographic order of their one-line notation as a₀,…,a₅₉. Likewise list all six permutations of three letters as s₀,…,s₅. Permutations act by function composition, (ab)(v)=a(b(v)); cyclic coordinates are additive. Label (aᵢ,j) in P by 3i+j, and (sᵢ,j) in Q by 2i+j, starting at zero. Each parenthesized row in the table is a **set**. Reading left to right, the generators in the last column certify the rows: if the first entry is x and the corresponding generator is g, the set is x⟨g⟩, with |g| the indicated row length. All entries are in the stated factor.

|Factor and family|Rows|Generators|
|---|---|---|
|P, R₃|(0,4,8); (37,50,54); (6,51,78); (36,75,108); (7,65,144)|4,16,57,87,46|
|P, B₃|(37,51,65); (4,50,75); (3,54,108); (36,78,144); (6,7,8)|14,67,45,84,1|
|P, R₂|(0,39)|39|
|P, B₂|(39,3)|36|
|Q, D|(0,1); (2,3); (4,6); (7,10); (8,9)|1,1,2,5,1|
|Q, T|(0,6,8); (1,7,9); (2,4,10)|6,6,8|

Write [F] for the union of rows of a family F. Within each of the six listed families the rows are disjoint. In P, for i=2,3, the indicator difference 1_[Rᵢ]−1_[Bᵢ] is δ₀−δ₃. In Q, [D]=[T] ⊔ {3}. All these assertions are direct comparisons of the displayed sets.

### Exchange six points in one layer

Write F⊠L for the family of Cartesian products of one row from each factor. Each product is again a left coset. In K put

    R = (R₃ ⊠ D) ∪ (B₂ ⊠ T),   B = (B₃ ⊠ D) ∪ (R₂ ⊠ T).

Each family contains 28 disjoint rows of size six. For cross-terms, [R₃] avoids [B₂] and [B₃] avoids [R₂] in P. Subtract the two indicator functions on K: the difference is (δ₀−δ₃)⊗(1_[D]−1_[T]), i.e. δ_(0,3)−δ_(3,3). Put e(i)=(3i,3) in the (P,Q) numbering. Thus R and B have the same support except that R has e(0) where B has e(1).

In A₅ the setwise stabilizer of the first and third letters as an unordered pair has order six, with labels 0,7,10,27,30,33. Fixing the remaining coordinates at the values specified by e makes H′={e(0),e(7),e(10),e(27),e(30),e(33)} a left coset in K. It misses [B]: over Q-label 3 the only contributing P-labels are those of [B₃], and none of 0,21,30,81,90,99 is there. Set U=B∪{H′} and V=R. Now [V]⊂[U]. The difference consists of

    {e(1),e(10)} ⊔ {e(27),e(30),e(33)} ⊔ {e(7)}.

The first set is a left coset of an order-two subgroup: a₁⟨a₈⟩={a₁,a₁₀}. The second is a left coset of an order-three subgroup: a₂₇⟨a₁₀⟩={a₂₇,a₃₀,a₃₃}. These identities are checked in the same five-letter permutation table. The last point will be left unused.

### Finish the packing

Take G=K×C₆. In each of the five nonzero layers use the 29 rows of U. In layer zero use the 28 rows of V **and** the two exceptional cosets of orders two and three. For every v∈K outside [U] include the vertical row {v}×C₆. These are all left cosets. Distinct verticals are disjoint, no vertical touches a horizontal, and the construction within each layer is disjoint. The only unused point is (e(7),0).

Since |K|=2160 and |[U]|=174, there are 1986 verticals. The total number of order-six rows is 5·29+28+1986=2159. The subgroup indices are therefore 2160 (2159 times), 6480 (once), and 4320 (once). Every pair involving 2160 has gcd 2160, and gcd(6480,4320)=2160 too. Thus no pair meets the required lower bound 2161. ∎

### Reproducibility and scope

The proof needs only the short table above and finite set arithmetic. The provided standalone scripts do not call a solver, download data, or read each other's output. They verify the entire configuration, not a sample. Run `python -I -B sunprize_coset_h4alt_compact.py` (19-letter permutations), `node sunprize_coset_h4alt_replay.mjs` (right stabilizers), or `python -I -B sunprize_coset_helper4_final_audit.py` (orbits and closure under xy⁻¹z). The latter two enumerate all 2,333,880 pairs. All agree on the unique unused point, mixed-radix identifier 1530.

Sun's original question and prize: https://mathoverflow.net/questions/316709/a-challenging-problem-on-disjoint-cosets ; original paper: https://arxiv.org/abs/math/0501451 . Menon, *Two Questions on G-harmonic Tuples*, https://arxiv.org/abs/2608.15873 , gives the different example (6,6,6,10,15) in A₅, whose repeated index 6 is already ≥5; that tuple is not a counterexample to the inequality proved false here. This result does not claim that all public or unpublished submissions have been surveyed.

