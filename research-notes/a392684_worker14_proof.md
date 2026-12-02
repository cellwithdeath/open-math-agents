# A392684: sharp order-fourteen certificate

An integer n is a sum of fourteen positive integers whose LCM is a product of fourteen consecutive positive integers if and only if n >= 2397. The certificate below is for this order only. It does not use the S/T/U/V tables, an uploaded result, or order thirteen. There are no unresolved residue classes.

**Replay.** In this directory run `python -B a392684_worker14_verify.py` (CPython 3.10+, standard library only, assertions enabled). It recomputes from the factorials, without any input tables and without writing files. `python -B a392684_worker14_literal.py` independently reconstructs three full positive examples (including one example exclusive to each slope under the certificate); examples are not a substitute for exhaustive verification.

## Lower bound and finite prefix

Every possible consecutive product is divisible by 14! since its quotient by 14! is an integer binomial coefficient. The maximal primary factors of 14! are 2048,243,25,49,11,13. Assign each of these to one part divisible by it. A part assigned primary factors q has size at least their product, hence at least 1+sum(q-1) over its assignments (including an empty assignment). The lower bound is therefore 2397.

At start 1 choose anchors Z=(2048,243,25,49,11,13) or (2048,243,25,49,143), of LCM 14!. Put g=|Z|, s=14-g. Every remaining sum v from s through 14!/g!-1 is realizable by s positive divisors of 14!. Indeed expand v with successive radices 14,13,...,g+1, taking weights w=1,14,14*13,... . Each nonzero digit gives a part d*w where 1<=d<r for the current radix r; it divides 14! since w=14!/r!. There are at most s such parts. While fewer than s, one part is greater than one. For digit d>1 split off w. For d=1 and w>1, use the previous radix r+1: split w into w/(r+1) and r*w/(r+1), again legal digit parts at the smaller weight. This proves the two inclusive intervals [2397,121083348] and [2517,726488267].

## Affine parts and prime ownership

Use d_i dividing C_i=i!(13-i)!, for slots i=0,...,13. Then X_i=d_i(t+i) divides P(t)=product(t,...,t+13) at every positive start t: the quotient for d_i=C_i is binom(t+i-1,i)*binom(t+13,13-i). A legal owner for prime p is an i for which this quotient is not divisible by p. If C_i/d_i is also prime to p, then X_i realizes the full p-primary of P(t).

For any p occurring in P choose a slot i maximizing v_p(t+i). For each p^h up through this maximum the multiples in the block consist of slot i and the other slots at nonzero distances divisible by p^h. Beyond the maximum there are neither moving multiples nor such distances (otherwise p^h<=13 and any fourteen-term block has a multiple). Summing gives v_p(P)=v_p(t+i)+v_p(C_i). Thus an owner always exists, and one may use a slot with p | t+i. Primes >13 occur in at most one factor and do not divide any C_i. For 11 and 13 retain their full C_i-parts everywhere. For 5 and 7 it suffices to retain their C_i-parts whenever p | t+i. This is stricter than necessary and does not require a lookup modulo 25 or 49.

For 2 and 3, the exact legal-owner test above has period 16 and 27 respectively: for lower index b<=13<p^h, Vandermonde gives binom(x+p^h,b)=binom(x,b) modulo p, since all binom(p^h,j) for 0<j<=b vanish mod p. Apply to both binomial factors. The verifier computes owner masks from actual products at the 432 representative starts 432,...,863.

## Uniform fine interval and coarse moments

Set H=4200. The six fine slots are 3,4,5,8,9,10, and their multipliers sum to H. For **each** t modulo 35, impose d_i|C_i and p not dividing C_i/d_i whenever p is 5 or 7 and p | t+i. None of these C_i contain 11 or 13. All integer moments from 4H=16800 through 9H-1=37799 are attainable by these six slots under those rules, not necessarily by the same six multipliers at different starts. The standalone verifier proves the interval by matching triples of exact complementary sums. For each triple its local moment (after subtracting 3 or 8 times its sum) is y+2z. After factoring out 3H, the right triple contributes its local moment plus five times its sum. The inner shift-and-union computes the exact support.

Let k' be 6048 or 8064 (a slope parameter, not the number of parts). Outside the six fine slots enumerate d_i=H*s_i dividing C_i and retaining its full 5,7,11,13 parts. Require sum(s_i)=k'-1; hence total slope A=sum(d_i)=H*k'. Record m=sum(i*s_i) and the two bit masks of slots retaining the full 2- and 3-parts. These data are obtained by splitting the eight coarse slots into two groups of four and joining complementary sums; masks combined by OR always come from the same joined configuration. Intersect each with the appropriate legal-owner mask at start t; both intersections must be nonempty.

Each surviving m now offers all total moments B in [H*(m+4),H*(m+9)-1], i.e. five complete cells. For n=A*u+H*v+r, 0<=v<k', 0<=r<H, try j=0,...,12 and t=u-j. We need B=n-A*t=H*(j*k'+v)+r, so checking the bit j*k'+v in the expanded cells suffices for every r simultaneously. Legality depends only on u-j modulo 432. The entire integer row repeats with period H*432*k'. This computation uses no reflection and no negative-start witnesses.

## The two-row meet

The cell coordinate is x=floor(n/H). The two cell periods are 2612736 and 3483648. The standalone calculation certifies exactly 52312 and 69890 cells respectively not marked by these two *restricted constructions*, out of their own periods. Reduce both missing sets modulo their period gcd 870912 by folding the bitsets with OR; the folded sets have empty intersection. Thus no integer cell can be missed by both. Equivalently, all 10450944 cells of the common period, i.e. 43893964800 integer residues, are covered. No independence or density assumption enters this meet.

For n>=13*33868800=440294400, u>=13 for either slope, and every reconstructed t>=1. The finite prefix goes to 726488267, so positivity and the tail overlap. This proves the stated threshold.

## Implementation independence and scale

The discovery engine used a C# triple/tuple enumerator, bit lanes, and an optional reflection. The final standalone verifier does not import that engine, use its cache or reflection, or read the preexisting V. It changes the coarse split and grouping, uses its own fine fixed-sum enumeration and exact prime tests, and joins the two gaps by the gcd projection. The main certificate is the verifier source and this argument, not the exploratory gzip files. Literal outputs are recorded in `a392684_worker14_examples.jsonl`.

**Observed standalone replay:** the fine test passed 35/35 starts; the two folded projections had 52308 and 67326 cells, with zero in common. Elapsed time 286.69 seconds on the shared host. Full integer-period size and first-step counts here refer to intervals proved, not sampled. Replay requires no precomputed file. The exact literal checks were at n=726488268 and n=43893964800000000000, 43893964800000025199.
