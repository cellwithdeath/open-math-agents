# A392684: an independent centered rescue with one pair per high digit

This is an implication from a divisibility lock, not a proof that the moving slopes produce that lock. Let 30<=k<=96, let A>=1, choose H=(floor(k/2)+1)A or H=kA, and suppose **positive** N is divisible by every prime power <=Gamma. A certified row applies to **every** c with |c|<=H and yields k positive integers of sum N+c and LCM a k-term consecutive product. No owner's bank or tables are imported by the verifiers. A failed search only means this generator did not certify the input.

## Lemma and reconstruction

Write h=floor(k/2), j=floor((k-1)/2), u=h-j, C=j!(k-1-j)!, T=N/B. Put coefficient C at offset 0 and, for even k, coefficient 2 at the unmatched offset +h. All parts have the form d_i(T+i-j). The unmatched offset contributes c0=2hu. Choose a digit width q>=2, set a=q-1. At offsets +1,+2 put q-z+,1+z+, and at offsets -1,-2 put q-z-,1+z-, with 0<=z+,z-<=a. Their slope is 2(q+1); their signed residual z+ minus z- gives every integer in [-a,a].

Each **high** digit uses only the two slots at +d and -d, with coefficients D(q+z), D(q-z) respectively, |z|<=a, D>=1. The slope is 2Dq, independent of z; the change in offset is 2dDz. If the old attainable interval is [-r,r] and 2dD<=2r+1, the translates for consecutive z have no integer gap, so the new interval is exactly [-(r+2dDa),r+2dDa]. The test is repeated at distances 3,4,... until r>=H+|c0|. The high weights need not be mixed-radix prefixes. In reverse order, with old radius r, clamp floor((residual+r)/(2dD)) to [-a,a] and subtract the corresponding digit: the interval argument keeps the residual within [-r,r]. Decode the tiny last residual with z+=max(residual,0), z-=max(-residual,0).

With m high digits there are s=j-2-m unused symmetric distance pairs, not j-2m. Let U be the sum of all digit coefficients (both sides, independently of the selected digits); choose an even smooth B>=C+U+2u+2s. The center coefficient **remains C, not B/2**. We need exactly s positive padding values summing to R=(B-C-U-2u)/2, copied unchanged to both sides. One implementation multiplies consecutive primes, beginning at 2 and cycling at a preset cutoff, until the product reaches the specified lower bound for B. It certifies its prime powers explicitly. To construct padding, choose different prime-power radices <=K with distinct underlying primes, invert the positive digit expansion via divmod(v-1,b), and split digits d to (d-1,1), or undo the preceding radix at a unit digit. The generator rejects an insufficient expansion. The fixed padding coefficients, not the entire theoretical digit range, enter the period calculation. All their prime factors are <=K; their full factorization is checked by multiplying the extracted powers. The sum of the k coefficients is now B and their signed moment is c.

## Prime-wise sufficient period, without Gamma >= 2^(k+1) K^2

Initialize the requirement on T at each prime p<k with m_p=p^{1+floor(log_p h)} (so it is p if p>h); at other primes initialize m_p=1. Then every nonzero offset b has v_p(T+b)=v_p(b) for p<k. Thus the central part CT carries the entire small-prime contribution of the moving product. Primes p>=k appear at most once among the moving factors, which are all retained.

For a noncentral slot i set F_i=i!(k-1-i)!. Its complementary product Q_i (all moving factors except T+i-j) is divisible **both by T** and **by F_i**. The former is the central moving factor; the latter follows from the factorial divisibility of the consecutive factors on each side of i. Thus a required coefficient primary p^e need not be imposed on T at all when p^e divides F_i. Otherwise increase m_p to at least p^e. At a fine slot take the maximum primary over integers 1..q; at each high slot this maximum is exactly p^{v_p(D)+floor(log_p(2q-1))}. At a pad slot use just its actual primaries. Do not subtract v_p(F_i) from an outstanding exponent: the proof uses the **LCM**, not the product, of T and F_i. This ensures every constructed part divides the moving product for all digit choices and all c at once. Together with the preceding carrier argument the LCM is exactly the product.

Finally set g_p=p^{v_p(B)} m_p and Gamma_*=max_p g_p (missing factors equal 1). The lock implies divisibility by all g_p when Gamma>=Gamma_*, even though their product or B may dwarf Gamma. Consequently T=N/B is an integer divisible by all m_p. For every row the verifier checks `prod(g_p)/B>j`, so every **positive** N passing the lock yields start T-j>=1 without any separate lower bound. This is also immediate from the center stabilization at p=2, but we explicitly check it. All k literals are d_i(T+i-j).

## Fixed-bank integration at orders 40..51

Input A is exactly `fixed(k,k,65536,3,5)[6]` supplied by the owner; its numerical values are embedded in `a392684_worker_uniform_center_fixed.py`. All rows below use the larger bound H=kA, K=8192 for padding, and the 257-cutoff cyclic prime slope. `m` counts high pairs (two slots per pair), in addition to the two fine distance pairs and s fixed symmetric padding pairs. These are sufficient Gamma values, not claims of optimality.

| k | q | high weight rule | m | s | Gamma_* |
|---|---:|---|---:|---:|---:|
|40|8190|geometric|6|11|10604499373|
|41|8190|geometric|6|12|10604499373|
|42|8190|geometric|6|12|10604499373|
|43|420|gap-bound smooth|8|11|30517578125|
|44|420|gap-bound smooth|8|11|30517578125|
|45|4095|geometric|7|13|137858491849|
|46|8190|geometric|8|12|1792160394037|
|47|8190|geometric|8|13|1792160394037|
|48|8190|geometric|8|13|1792160394037|
|49|8190|gap-bound smooth|7|15|3138428376721|
|50|4095|geometric|9|13|23298085122481|
|51|8190|geometric|9|14|23298085122481|

The test file compares with the exact (integer ceiling) direct-lock size at 40,42,44,46,50 using the explicitly supplied z. At 48 the reported 76-bit lock is already strictly larger than the 41-bit threshold; no z is assumed. No estimate of an unreported odd-order lock is used. This does not by itself establish the direct-lock antecedent at the odd orders. The independent generator is applicable throughout 30..96; there is no assertion that all conceivable (A,Gamma) pass.

## Replay

From the research directory, `python -B a392684_worker_uniform_center_fixed.py --literal` replays all 12 prescribed rows and tests literal sums, k parts and LCMs at both extrema and carry boundaries. Add `--json` to export all periods, pads and weights to stdout. E.g. `from a392684_worker_uniform_center_fixed import get; from a392684_worker_uniform_center import witness; row,_=get(40); start,parts=witness(row,N,c)` constructs a witness for the actual given N,c and checks the claimed equalities. For independent inputs: `python -B a392684_worker_uniform_center.py k A Gamma --wide --period --literal` (replace k,A,Gamma by integers); add `--N N --c c` for literal output. Without `--wide` the bound is (floor(k/2)+1)A. `--selftest` verifies H=k*2^k at every k=30..96 with Gamma=2^64, an explicitly labelled secondary stress test, not the owner's moving slopes. All tools use only the Python standard library. No bitsets, Lean, external messaging, or changes to anyone else's files.
