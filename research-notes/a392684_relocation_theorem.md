# A392684: relocating prime powers proves every order k ≥ 52

**Partial theorem.** For every integer k≥52 and every n≥2^k−2 there is a decomposition of the required kind. This is a theorem for *all totals* at these orders, not a solution to the original question at all orders. The new certificates cover [52,63] and [64,175]; the [previous theorem](a392684_units.md) covers [176,∞).

## Moving the complete primary to a spare slot

Fix a positive start t. Write P=∏(t+i), 0≤i<k. Every baseline factor t+i is retained. The previous method normally requires the coefficient in slot i to divide C_i=i!(k−1−i)!. Here **do not impose that sufficient condition on the reserved slots**. Assign every prime p<k its own distinct spare index j and use coefficient

    e_j = p^(v_p(P) − v_p(t+j)).

Then e_j(t+j) divides P, and its p-valuation is v_p(P). For all primes ≥k there is at most one multiple in the moving interval, and its full value is retained because every coefficient is integral. At unused spare slots the coefficient is 1. Every ordinary digit coefficient still divides its slot factorial. Thus the LCM is exactly P. No factorization of arbitrarily large inputs is used by the coverage certificate.

In a bin [l,u] write h=floor(l/2), H1=floor(u/2), pcount=π(u−1). Fix the m disjoint distance-h top pairs **before** assigning any primes, taking as the designated last pair (floor(h/2),floor(h/2)+h). It straddles every actual center floor(k/2) in the bin by at least d=min(h−floor(h/2),floor(h/2)+h−H1). At least h−2m edges survive in the fixed adjacent matching. Choose one fine edge and at most min(h−2m−1, floor((l−pcount)/2)−m−1) low edges. These inequalities separately guarantee enough adjacent edges and at least pcount *individual* spare positions. The digit weights, congruences and signed endpoints are those of [the unit-group proof](a392684_units.md); the verifier checks them with this new placement and d, not with a statistical spacing assumption.

Let cap be the extra mass reserved by the slope band and T=floor(cap/pcount). If every full moving p-primary for p<k is ≤T, the correction mass Σ(e_j−1) is ≤cap. The ordinary positive digit construction therefore works at every slope a in the certified band [a_min,A]. If it fails for a positive start, there must be a prime p<k with p^v_p(P)>T. At a maximum-valuation index i, v_p(P)=v_p(t+i)+v_p(C_i), by counting the other multiples of each p-power at distances divisible by that power. In particular t+i is divisible by Q_p, defined as the smallest positive power of p such that

    Q_p · p^v_p((u−1)!) > T.

Indeed v_p(C_i)≤v_p((u−1)!) and t+i is divisible by p (there is a multiple of p in any k consecutive integers). This implication is uniform in the location of the moving interval. In an arbitrary closed interval of length V there are at most Σ_(p<u) (1+floor(V/Q_p)) possible integers divisible by at least one Q_p. The same divisibility persists after multiplying by any positive integer. This simple deterministic count replaces the weighted packing estimates.

## Lock and rescue

Take H=2^z, G=ceil((H1+1)A/H), and X=floor(sqrt((A−a_min)/(2G))). For each g∈[G,2G], the integers f with gf in the slope band include at least X² consecutive integers. In the absence of a witness, each such f divides a marked integer v=f(t+i) within H of n/g, since |t+i−n/(gf)|≤floor(k/2)+1. Their number is bounded by the preceding sum with V=2H. For marker primes in (Y,X], every pair divides some such f; different sites share at most L markers with (Y+1)^(L+1)>2H. The verified [pair-clique inequalities](a392684_stratified.md) force a site divisible by the entire marker product for every g.

For the bins in [64,175], the verifier checks the original two-stage common-offset and centered-rescue tests. For [52,63] the marker product is already greater than 2(H1+1)A. Thus the offsets c_g=n−gv have the same residue modulo that product and all satisfy |c_g|≤(H1+1)A, hence are **identical**. Every g in [G,2G] therefore divides the same N=n−c. Each prime power ≤G divides one of these g, so G itself is a valid primary threshold for the [centered rescue](a392684_cluster_lock.md). The direct checker tries power-of-two digit caps K and accepts only after checking the center factorial size, primary bounds and count of required slots, including 2i+j≤floor((l−1)/2). No smaller primary bound is inferred from numerical examples.

For k≥65 use the previously proved two-start finite prefix. For 52≤k≤64 the [finite-prefix construction](a392684_worker_uniform_lift.md) reaches at least (k+1)!/2, as independently checked for every k. Above that value the starts used here are positive and N/(2 C_center)>floor((k−1)/2): indeed uA<l!≤k!, so n−kA>(k−1)k!/2, and 2 C_center≤2(k−1)!. This more than suffices for the prefix-to-rescue junction.

## Replay

Use standard Python with assertions and fresh JSON paths:

```
python -B a392684_direct_cover.py 52 63 direct.json
python -B a392684_fixed_slots.py cover 64 175 fixed.json
python -B a392684_fixed_witness.py direct.json
python -B a392684_fixed_witness.py fixed.json
python -B a392684_worker_uniform_lift.py
```

The 6 and 17 adjacent bins respectively have compact JSON SHA-256 `ff84788507e09b0d4fe161d50a1932a8d3b0a34ce1318058b3c6a510f319e6a8` and `b81dbdf6cbe326a32b94fdcc341a191773ccd3cca0eb4fa6e390b08451cafa27`. The independent witness decoder tests 36+136 actual sums and LCMs, including 412+3176 reassigned multipliers **not** dividing the corresponding slot factorials. The literal tests are a check on the new construction, not the reason it covers infinitely many inputs.
