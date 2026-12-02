# A392684: simultaneous modular digits lower the sufficient order to 352

**Theorem.** For every k ≥ 352 and every n ≥ 2^k−2, n is a sum of k positive integers whose LCM is the product of k consecutive positive integers. The new proof covers k=352,…,959 inclusive; [the preceding certificate](a392684_medium.md) begins at 960. The conjecture at all orders is **not** claimed.

### Two linear forms, one pair of digits

Consider a bin of orders [l,u]. Put h0=floor(l/2), h1=floor(u/2), h=floor(k/2), p=π(u−1). All multipliers must divide their slot factorials C_i=i!(k−1−i)!. As before, let C* be the gcd of these for order l; it divides every C_i throughout the bin. In the computation a positive integer J and bases b_s (low) and c_j (top) are chosen with J·R·P dividing C*, R=∏b_s, P=∏c_j and W=R·P. For each low base b the verifier finds positive **divisors of J**, each at most m_b, realizing all residues mod b. No assertion that the representatives are consecutive is needed. For the top bases it requires that each integer through 2 max(c_j)−1 divides J and, separately, each through h0 divides J. These are exact finite tests; acceptance does not depend on the search finding optimal bases.

For a trial start t reserve the canonical owner slots (at most p): as in the other papers, a slot maximal in v_p(t+i) supplies the full p-primary when it retains the p-part of C_i. Other slots may use arbitrary divisors of C_i. On adjacent low slots (i,i+1), at prefix D=∏ of preceding low bases, use Dx,Dy. For the outstanding normalized target slope S and moment B, choose y ≡ B−iS and x ≡ S−y modulo b. Then S−x−y and B−ix−(i+1)y both divide by b **exactly**. This uses the determinant 1 of the two-by-two integer matrix, not independent density estimates. Having removed the fixed unassigned multiplier-1 slots and owners first, induction through the low bases fixes both forms modulo R. Bounds are uniform in n,t: the total low coefficient mass is at most U=Σ2D m_b. Offsets may vary with the chosen positive representatives; the high digits compensate for the actual result.

### Slots, the high digits, and endpoints

Use four disjoint top pairs at fixed distance h0, from (i,i+h0) for 0≤i<h0. At least h0−p survive. Choose the last pair first so its endpoints straddle the *actual* h by at least d=floor((h0−p−(h1−h0)−1)/2). In the initial matching, at most d slots are lost requiring i≤h−d, and at most d+(h1−h0) requiring i+h0≥h+d. Thus more than p candidates pass these geometric conditions before deleting owners. Choose the other three pairs from the survivors. At least h0−p−8 edges survive in the separate initially disjoint adjacent matching after all owner and high-pair slots are removed. This suffices for one fine pair and all low pairs (whose number is at most h0−p−9). All placements may depend on t but the slope band **does not**.

Scale the fine pair and all top pairs by R. On the fine pair use h0−v,1+v, with v=0,…,h0−1. On a top pair j (left endpoint first) use D_j(c_j+y_j−z_j),D_j(1+z_j), where now D_j is the *top* prefix and 0≤y_j,z_j<c_j. All these scaled coefficients divide C* by the budget above. Write C0=h0+1+ΣD_j(c_j+1); the untuned high contribution to the slope is RC0. Given a slope a in the verified band [A_min,A], after subtracting the low and fixed coefficients the remaining slope is divisible by R. Their total mass is ≤U+u+E0 provided the owners' excess over unit coefficients is ≤E0=floor(W/128). The code requires A_min≥RC0+U+u+E0 and A≤RC0+W/4. Thus the required tuning ΣD_j y_j is an integer between 0 and P−1.

At fixed tuning y, varying z,v moves the moment through **every** point of an arithmetic interval of step R: the steps in R-units are v+h0 ΣD_j z_j, ranging from 0 through h0 P−1. At the minimum the designated largest pair puts ≥W on its left member; at the maximum it puts W on its right member. Its distance from h is ≥d, while the total mass besides that one W is ≤A−W at distance ≤h1. The verified inequality 2(dW−h1(A−W))>A therefore puts both nearest-integer endpoints of the target cell inside the interval. The low congruence for the moment guarantees that the desired n−at lands on the correct progression, not just between the endpoints. Here t=nearest(n/a)−h. Consequently a failure for a positive start forces some owner ≥floor(E0/u), with its canonical prime powers dividing t+i.

### From the moving band to all totals

Use the [interval-majorant packing and the two-stage offset lock](a392684_medium.md) unchanged, with this new heaviness threshold and polynomial span H=2^44 for all the published bins. Each actual failed site is heavy for the single bin majorant; uniformity is in both location and order. For the centered rescue choose the size K from a short list and directly check the numerical hypotheses. If i distinct prime-power radices first pass 4uA and j first pass the maximum centered factorial, each side needs 2i positions for its pairs and at most j to encode the symmetric padding before splitting. Unlike an estimate charging 3 max(i,j), the exact sufficient test is 2i+j≤floor((l−1)/2). The code also checks positivity, the common-offset precision, and each primary bound against the lower Γ. Thus the rescue contradiction and the [two-start finite prefix](A392684.md) apply to every total n in the conjectured range, not only to a bounded table of n.

### Replay and independent checks

Use normal Python (no `-O`); the three output paths should not exist yet:

```
python a392684_residue_digits.py cover 352 383 r1.json
python a392684_residue_digits.py cover 384 511 r2.json
python a392684_residue_digits.py cover 512 959 r3.json
python a392684_modular_witness.py
```

The first three runs certify 3, 8, and 32 adjacent bins respectively. Their compact JSON SHA-256 digests in order are `6dbe10dbfe5ca0c5eb0e7c1a2e3361d61102e7d55f3d2e612b869acea0d9351e`, `1bcf2963afbd50e286fd0f71d7067d89eb3e826c2747fc71a5068c939a2b616b`, `3b766b42f35068d4269dc84efcd77c40201b9260f46445db94d7a04352256eda`. `a392684_modular_witness.py` separately reconstructs 45 actual positive decompositions, including both ends of the slope and target-offset bands, and verifies numbers of parts, sums, multiplier divisibility and literal LCM/product equality. It tests the modular construction, not all possible totals; the interval proof and certificates above supply the universal quantifier.
