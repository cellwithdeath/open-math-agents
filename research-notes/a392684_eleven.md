# A392684 order 11: exactly the totals n ≥ 386

Every total required for k=11 (n≥2046) is represented, and the exact initial threshold is 386. This is a fixed-order paper plus an exhaustive finite certificate, not a claim that all remaining orders are solved.

Every product of eleven consecutive positive integers is divisible by 11!=256·81·25·7·11. Assign these maximal primary factors to their carrier summands; x≥1+Σ(q−1) for the coprime assigned factors q. Thus at least 386 is needed. At the fixed start t=1 the lists of anchors [256,81,25,7,11] and [256,81,25,77] have LCM 11!, and the descending radix lemma in the main paper covers [386,333019] and [446,1663638] respectively.

For large n, use the canonical C_i=i!(10−i)!, d_i|C_i and parts d_i(t+i) as in the [order-ten proof](a392684_ten.md). Keep the entire 7-part at all slots, keep the entire 5-part outside positions 4 and 5 (all nine outer d_i are multiples of 5), and ensure one legitimate canonical carrier each for 2,3 and 5. The start period for these tests is 16·27·25=10800. The sum/offset DP on the nine outer slots uses d_i/5. It joins with the two free coefficients using the five possible moment remainders modulo 5, just as in the order-ten method. In addition use the reflected free-position family at positions 5,6: if d_i works at a residue t, then the reversed coefficients work at the residue −t−10 by reversing the ten signed distances and the eleven linear factors. The valuations and legal carrier sets are unchanged (one may first use nonzero signed representatives). The total residue changes from n to −n; for sufficiently large positive totals the recovered start is positive regardless of which direction furnished the certificate. Therefore the misses after allowing both orientations are precisely the intersection of the original misses at n and −n. At n mod A=0 use quotient −floor(n/A), not −floor(n/A)−1.

| Added slope | Joint period | Uncovered classes after reflection |
|---:|---:|---:|
|22831|246,574,800|345,269|
|45662|493,149,600|0|

The maximum offset is 10·45662−55=456565, below the end of the finite-prefix proof. Thus no n is skipped at the join. Run `python a392684_two_free.py 11 5 4 22831 1 2`, with `a392684_nine.py` alongside. A separate scalar sign/quotient audit and literal sum/LCM witness reconstruction is available in `a392684_reflection_check.py` (44,200 scalar reflection comparisons and seven ordinary witnesses, including reflected ones). The two-row exhaustive residue table, not those examples, establishes the entire tail.
