# A392684: two starts cover the entire finite entry range for bounded integer affine methods

**Theorem (paper, partial result on the original conjecture).** For every k≥65 and every integer

    2^k−2 ≤ n ≤ 3(k+1)!−1,

there are exactly k positive integers of sum n whose LCM is a product of k consecutive positive integers. In fact their common LCM can be chosen to be k! or (k+1)!, i.e. the starting factor t is 1 or 2. No Lean claim. The subsequent reduction removes the need to check any unspecified initial exceptions in a uniformly bounded affine-tail approach; the actual all-n affine-cover theorem is still missing.

### High digit filler, in at most k−2 slots

Use the ascending radices 2,3,…,k, *omitting* 6,10,12,14,15, then append 48,50,63. The replacement is exact: 6·10·12·14·15=48·50·63. There are k−3 radices and their product is K=k!. For K=(k+1)!, append one more radix k+1; there are k−2 radices. In either list write F_i for the product through radix r_i. Every digit 1≤d<r_i divides F_i. In the initial ascending portion, every prime power ≤r_i was retained (none of the five omissions are prime powers), so F_i is a multiple of lcm(1,…,r_i). Just before the replacements the prefix is already divisible by lcm(1,…,k), and 63≤k. The last optional radix only requires digits ≤k.

For 0≤R<K, the standard high-digit expansion is R=∑d_i(K/F_i), 0≤d_i<r_i; this is ordinary repeated Euclidean division by the successive weights K/F_i. Each nonzero term divides K because d_i|F_i. We can split any nonunit term without leaving the allowed class: coefficient d≥2 becomes d−1 and 1 at the same position; for d=1 and K/F_i>1, rewrite it as r_(i+1)·K/F_(i+1) and split into r_(i+1)−1 and 1. Thus for k−2≤s≤k, every s≤R<K is the sum of exactly s positive divisors of K. Splitting cannot halt early: if all summands are 1 their count equals R≥s.

### Getting from the lower threshold to the two-anchor range at t=1

Put K=k!, and take the maximal powers of each prime dividing K as pairwise coprime anchors. With h anchors of sum A and product K, every total in [A+k−h,A+K/h!−1] is realized: for the remaining R use the descending radices k,k−1,…,h+1 with low-order weights P_i=k(k−1)…(k−i+1). Each allowable nonzero digit dP_i divides K since d≤k−i. A digit ≥2 splits into d−1 and 1; for P_i>1, first rewrite P_i=(k−i+1)P_(i−1) and split. There are at most k−h digits, and R≥k−h guarantees sufficient splits. Add the anchors; they preserve LCM K.

The first lower limit is at most 2^k−2: the anchor B=2^v₂(K) is ≤2^(k−1); each odd primary is ≤3^(k/2), since v_p(K)≤k/(p−1) and p²≤3^(p−1) for odd p≥3. The sum of the odd anchors is ≤k·3^(k/2)≤2^(k−2) for k≥65 (square and check 16 k² 3^k≤4^k at 65; the ratio decreases thereafter). Adding the at most k fill slots proves the bound. This initial anchor estimate and descending construction are given in detail in `a392684_endpoint.md`.

While h≥3 replace the two smallest anchors a,b by ab. These intervals overlap. Indeed the largest anchor stays ≥B, and ordered distinct anchors ≥2 have ith value ≥i+1. Hence the product of the other h−2 anchors is ≥(h!/6)B, including h=3. Consequently K/h! ≥ ab·B/6 ≥ ab+k, since B≥2^floor(k/2)≥6(k+1). This makes the next lower limit A−a−b+ab+k−h+1 no larger than the preceding upper limit plus one. The upper limits increase under merging. At h=2 switch to the high digit filler above, giving [A+k−2,A+K−1]. Here A≥B≥k.

### Crossing exact multiples of K, at both starts

For either K, any anchor list of one or two divisors with LCM K and sum U gives [U+k−h,U+K−1] by the high filler, h the number of anchors. Starting from two anchors with sum A≥k and A≤K, consecutively use the lists [K], [K,K/2], [K,K]. Their intervals meet the preceding ones (K/2≥k); the half-K bridge is important for exact multiples of K. Thus all totals from A+k−2 through 3K−1 are covered. For the t=1 layer this joins the anchor chain, which began no later than 2^k−2.

At t=2 take K'=(k+1)!, and the two initial anchors B'=2^v₂(K') and K'/B'. They are coprime. Both are at most k!: B'≤2^k≤k!, while B'≥k+1 implies K'/B'≤k!. Their sum is ≥k and ≤2k!, so the second start begins no later than 3k!, overlapping the first start. It continues through 3K'−1. QED.

### What this changes for the infinite tail

Fix k≥65 and let F=(k−1)!. Consider the finite menu x_i=d_i(t+i) with 1≤d_i≤F (even without requiring d_i|F). For each fixed template the validity of the LCM condition is periodic on positive t: x_i|P iff d_i divides the polynomial ∏_{j≠i}(t+j); primes dividing any d_i or ≤k−1 are the only primes requiring attention. Equivalently use the exact finite residue criterion from `a392684_uniform_templates.md`. Then each template covers eventual arithmetic classes in n=A t+B, A=∑d_i, B=∑i d_i. Take a common multiple of all their n-periods; if the union covers all sufficiently large n, it covers every full residue class. For any n>max B the qualifying t=(n−B)/A is already positive, so it is represented without a further search. Here max B ≤ k(k−1)F/2=(k−1)k!/2 < 3(k+1)!. The theorem above takes care of everything below this bound. Therefore **for these k, proving that this family leaves no infinite congruence class uncovered is sufficient for the entire original problem**, with no finite exceptional range left to check. Conversely a hole in the family does not refute the original problem, because nonlinear or fractional constructions are allowed.

Implementation: `a392684_two_start.py` directly reconstructs and tests the original size, positivity, sum and LCM, including the joins and top endpoints; its first-start helper `a392684_factorial_bridge.py` uses a slightly different valid compression (6,10→60, plus optional pairs). The actual mathematical proof above uses the same 5→3 compression at both starts. Test results are evidence about these implementations, not a premise in the theorem.

Local replay: PASS 9,505 first-layer witnesses and PASS 2,072 two-layer checks of the original conditions. No official claim about the unrestricted tail.
