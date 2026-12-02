# A392684 — ruling out *different* fully concentrated sites across a structured slope band

This is a sharpening of `a392684_target_cells.md` and `a392684_smooth_rescue.md`. It addresses the quantifier gap between different slopes: one must not assume the same singular center N in their respective target formulas. Here the common N is **deduced** when each of a particular set of slopes meets a site divisible by all the small prime powers. We still do not deduce it for arbitrary partial heavy-prime sets.

Fix sufficiently large k. Use h,j,A,V,C,B=2C,L as in the previous proofs. Write m=∏_(p<k prime) q_p with q_p the largest p-power ≤k, and K=2^floor(k/32). Choose

    g = 2^(2k) ceil(3k A / (m 2^(2k))).

Take only the multiples a of g in [A−floor(V/2), A]. For each compute the prescribed start t_a=nearest(n/a)−h. Consider n large enough for all candidate starts to be positive. **Claim:** if every one of these a has an integer U_a divisible by m somewhere in [t_a,t_a+k−1], then n is represented. The U_a are not assumed equal, and their locations need not be the centers of their windows.

### A thinner emergency period

Again design centered coefficients of exact slope B, but every primary factor of the extra start period H will now be ≤max(k²,K²), rather than a power of V. We need all signed offsets |c|≤kA and can afford O(log k) both-side digit pairs. Take distinct primes p≤k, using largest p-powers b≤K as pairwise coprime radices. Each b>K/k. There are enough primes: lcm(1,…,k−1)≥2^(k−2)/(k−1), since each binomial coefficient in row k−2 divides this LCM (the factorial valuation formula gives at most one unit per p-power in the binomial valuation), and the maximum is at least the average. Thus at least order k/log k distinct primes are available. Use the first r radices until their product W exceeds 4kA. As log(K/k) is of order k and log A=O(k log k), r=O(log k); W≤4kAK=o(C). With D_s denoting radix prefixes, fill r consecutive distance-pairs (1,2),(3,4),… independently on each side by D_s(b_s−z_s),D_s(1+z_s). The banks have signed offset range c₀±(W−1), contain |c|≤kA, and each has constant mass S=ΣD_s(b_s+1)=W−1+2ΣD_s=O(W). Every primary factor of each term is ≤K².

As before put d_j=C, the even-k unmatched coefficient equal to 2, and set u=1 for even k, 0 otherwise. For symmetric padding expand R=C/2−u−S>0 on each side in positive digits using the same prime-power radix rule (extend the radix list as necessary). O(log k) digits suffice since log C=O(k log k). Split terms as in the preceding proof to obtain exactly j−2r places. All resulting primary factors are ≤K². The symmetric padding changes no signed offset, and the sum of all coefficients is exactly B. Put H=lcm(L²,all possible off-center coefficients). Thus H has primary factors ≤2^(k/16) for sufficiently large k. The same LCM proof gives a witness whenever BH|n−c, |c|≤kA, and n is sufficiently large.

Each odd primary factor of BH is ≤3^(k/2) 2^(k/16), since for p≥3, log p/(p−1)≤log 3/2. The 2-primary factor is ≤2^(2k) for sufficiently large k. These are bounds on individual prime powers, not on the size of BH.

### Different starts imply a common offset

We have m≥2^(k−2)/(k−1) as above, and log m≤π(k) log k=o(k log k). Since log A∼(k/4)log k, rounding in g gives 3kA/m≤g≤4kA/m for sufficiently large k. The quotients a/g form a consecutive interval of length d≥V/(2g)−1≥m/O(k²), since A/V=O(k). This d exceeds every odd primary factor of BH: sqrt(3)·2^(1/16)<2. Every positive prime power ≤d divides a member of this quotient interval. The common factor g supplies the required 2-primary. Consequently BH divides the LCM of the selected slopes a.

For each a in this subset take one of the hypothesized U_a, and set c_a=n−aU_a. All |c_a|≤kA by the location of U_a and rounding. Since g|a and m|U_a, all c_a≡n mod gm. But gm≥3kA exceeds the entire diameter 2kA, so **all c_a are the same integer c**. Every selected a divides n−c, hence BH divides n−c and the thinner emergency period yields the required witness. QED.

### What a still-unresolved prescribed total would require

For sufficiently large k, an unrepresented large n must (i) have a heavy site in every selected slope's moving window, since absence of heavy sites permits the target-first constructor (with slack V/2, use threshold slightly below log(V/(2k))/k; (log k)/8 still suffices eventually), **and** (ii) have at least one selected window with no site divisible by m. So the obstruction solely from entire-prime peaks, even at different positions for different slopes, is no longer a possible explanation. The unproved case permits partial prime sets, possibly different for each a. Congruence modulo a *single m* in the preceding locking argument is then unjustified. This is not a proof of A392684 or a reason to submit a root PR.

### Exact fixed-k version (in particular, not just an asymptotic result at k=65)

`a392684_cluster_lock.py` checks a sharper elementary certificate. Write d for the exact number of multiples of g in the band. Require gm>2kA, and for all primes p<k require

    v_p(B)+1+floor(log_p h) ≤ v_p(mg)+floor(log_p d).

Take K=floor(sqrt(d/(4k))) (round down exactly) and distinct-prime-power radices ≤K, with their count chosen so that W>kA+2h+1. Check explicitly that positive-digit padding fits the unused places. Each off-center coefficient has primary factors ≤K²; the computer does NOT iterate all centers or rely on a statistical sample for these conditions.

Indeed after locking, **m times each selected slope** divides N=n−c, so mg·lcm(1,…,d) divides N. The displayed condition gives B|N and v_p(T)>floor(log_p h) for T=N/B at every p<k. Then for δ=i−j≠0, v_p(t+i)=v_p(|δ|) and v_p(P)=v_p(CT)=v_p(N)−v_p(2). Each individual primary factor of 2d_i|δ| is ≤2hK²≤d, hence v_p(d_i(t+i))≤v_p(P), exactly as required. For p≥k the central slope B is prime to p, and the p-part of d_i divides T because it is ≤K²≤d and lcm(1,…,d)|N. This proves divisibility even if d_i need not divide T at the small primes; the central and large-factor LCM checks are unchanged. Signed offsets are recovered as before.

The integer conditions passed separately for **every k from 65 through 256 inclusive** (192 values). Direct summand/LCM checks were also run at k=65,80,128,256 and c=−kA,0,kA. This is a universal result in n under the stated complete-site hypothesis, at each of those k, not an experiment that samples all possible n. It does NOT show a partial concentration is harmless. Outside that explicitly certified range the earlier sufficiently-large-k argument remains asymptotic; no numerical onset is asserted.
