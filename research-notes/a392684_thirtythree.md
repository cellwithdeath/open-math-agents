# A392684: every order k ≥ 33

All seven orders 33 through 39 satisfy the original conjecture at every target n≥2^k−2. Together with the [previous result](a392684_forty.md) this proves every order k≥33. It does not assert the remaining orders 15 through 32.

## Slot-specific digits

Use a fixed order k, C_i=i!(k−1−i)!, h=floor(k/2). The [moving slope proof](a392684_relocation_theorem.md) normally checks digit divisibility with the gcd of *all* C_i. Instead give each adjacent low digit its own pair (i,j=i+1). For prefix D and base b certify actual bounded divisors of gcd(C_i,C_j)/D representing **all** residues modulo b. The chosen Dx,Dy therefore divide their individual C's. Choose y from the residual moment minus i times the residual slope modulo b, and x from the residual slope minus y modulo b. The two residual forms divide exactly by b. Write R for the final prefix, and U=Σ2D·(certified bound). For the fine pair check R·lcm(1,…,gap) divides both slot factorials. At each top pair check R·P_j·lcm(1,…,2b−1) divides both slot factorials, where P_j is the preceding top product. Top pairs all have the given distance gap, not necessarily h. The increasing normalized moment varies over the full interval of gap·P consecutive integers because its variable component is v+gap·ΣP_j z_j, 0≤v<gap, 0≤z_j<b_j. The designated last pair brackets h by d. With W=RP, B=gap+1+ΣP_j(b_j+1), the verifier requires R B+U+k+budget≤a_min≤a≤A<R(B+P) and 2(dW−h(A−W))>A. Thus all required slopes and both nearest-integer moment endpoints are covered. All positions used by a row are disjoint and at least π(k−1) individual spare slots remain.

## Avoiding a single exceptional 2-adic site at orders 33 and 34

At 35 through 39 use the [full primary relocation and direct marker lock](a392684_relocation_theorem.md) unchanged. At orders 33 and 34 give the prime 2 a separate budget T2≥the full 2-primary of (k−1)!; each odd prime gets budget T. Their total is ≤budget. Put Q2 equal to the least power of 2 (at least 2) with Q2·2^v2((k−1)!)>T2. It exceeds 2h. For a tested slope let c0=nearest(n/a); all potentially used moving intervals, in both orientations, lie in [c0−h,c0+h], so the union contains **at most one** multiple of Q2.

If none occurs, the entire moving 2-primary is ≤T2 by the canonical maximum-valuation identity, so relocate it as normal. If one occurs at c0+delta, read the tabulated placement and orientation for this delta. In the forward orientation this site's prototype index is h+delta; under reflection it is h−delta. The checker verifies exhaustively that the site is unused or outside for **each** integer delta from −h through h (and verifies every placement's divisibility and moment geometry independently). Reflection uses actual center k−1−h and start c0−(k−1−h); the signed target offset is reversed. This preserves both endpoint margins even for even k. If the special site is outside the selected window, relocate normally. If inside, it is the unique 2-adic maximum: its valuation is at least log2 Q2, and all other factors have smaller valuation. Keep the full 2-primary of its slot factorial on that one spare index, bounded by T2. This supplies the full moving 2-primary regardless of how large it is. Use distinct remaining spare indices for the odd primes. **Hence 2 contributes no failed-site class to the packing bound at these two orders.** The policy depends only on the potential exceptional position, not on assumed independence of prime valuations.

The deep-site count, exact prime-marker pair lock, common offset, and [balanced centered rescue](a392684_worker_uniform_center.md) are rechecked for each recipe, using its computed A for the moving and rescue proofs alike. The [verified finite prefix](a392684_worker_uniform_lift.md) extends above (h+2)A in each case, ensuring positive moving starts and N=n−c>0 beyond it. The rescue period forces a positive centered start independently.

## Replay

```
python -B a392684_position_verify.py --literal
```

`a392684_position_rows.py` and `a392684_position_routes.py` contain only small integer data. The verifier independently rebuilds the residue representatives, checks the indices, budgets, prime-count and common-offset inequalities, and recomputes the centered rescue thresholds. The optional test reconstructs 292 actual decompositions, including 268 canonical binary owners and eight reflected examples, and checks each LCM against the full consecutive product. No search program, cache, solver, or downloaded tables are needed for this replay.
