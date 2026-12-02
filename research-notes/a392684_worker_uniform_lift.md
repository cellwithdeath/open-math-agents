# A392684: two exact order-raising rules, their obstructions, and a finite entry interval

Scope: partial results, not an all-n proof. In particular neither lift of the published order-13 rows below covers the order-14 tail. No offset bitsets are used. The input from the local order-13 note is solely that its tail rows have positive integer multipliers of sum in `22839*{2,4,6,24,30}`, in either orientation. All other arguments below are independent of its certificate.

## 1. A uniform scalar order lift, applicable even to non-affine witnesses

Let `P=prod(t+i: 0<=i<h)` and let ANY h positive parts x have LCM P and total m. Adjoin the next factor y=t+h on the right or y=t-1>0 on the left. For each prime p<=h let q be its largest power <=h. If pq divides y put the full p-primary of h! into v; otherwise put the full p-primary of y into u. Multiply the specified factors, starting u=v=1. Then the parts

    u*x[0], ..., u*x[h-1], v*y

have sum `u*m+v*y` and LCM `P*y`. For a low p (pq does not divide y) the old LCM scaled by u already has the desired valuation. Indeed pq does not divide y, so u contains exactly its p-part, determined by y modulo pq. For a high p, every old moving factor differs from y by a nonzero distance d<=h, with v_p(d)<v_p(y); its valuation is v_p(d). Hence v_p(P)=v_p(h!), exactly the part supplied to the endpoint multiplier. For p>h, p cannot divide both y and P and neither multiplier introduces p. Thus the pair (u,v) depends only on y modulo the product of the pq. No information about the individual old parts is needed.

### Stronger no-go theorem: arbitrary finite integer scalar decorations fail for the actual order-13 input

Let h>=3 and take ANY finite bank of positive integral affine seed rows x_i=r_i(t+i). Suppose **both endpoint coefficients of each seed are less than (h-1)!**. Allow either orientation and any finite choice of positive integers U,V; they can depend on the seed and on the start class. Keep only starts where the old LCM is P. Then the augmented lists `(U*x_i, V*y)` with LCM P*y miss an entire progression `n=1 mod W`, no matter how U,V were chosen. This includes the scalar rule above, without assuming its particular values. We prove the stronger assertion to distinguish a defect of common rescaling from a defect of one choice of coefficients.

For every candidate let S=U*sum(r_i)+V. Choose W simultaneously divisible by all S, with W/S divisible by a sufficiently high power of every prime p<=h for each S. A concrete sufficient choice is `W=lcm(S)*product(p**e:p<=h prime)`, where e is greater than `2+2*floor(log_2 h)+max v_p(V*prod(r_i))` over the finite candidates and primes. Assume n=zW+1 is realized. Translate its integral start back to `t0=t-zW/S` and correspondingly `y0=y-zW/S`. The affine identity gives

    1 = U * sum_i r_i(t0+i) + V*y0.

If the consecutive virtual factors exclude zero, they are nonzero integers of one sign, so this is impossible. If y0=0, the h old factors are nonzero of one sign, also impossible. Otherwise t0+j=0 for one old slot and 1<=|y0|<=h. Let p divide |y0|. The p-valuation of y is v_p(|y0|), and v_p(P)>=v_p(t+j)>=e. Thus v_p(V*y)<v_p(P). Since the *old* LCM is P, the new LCM is `lcm(U*P,V*y)`; its required p-valuation forces `v_p(U)=v_p(|y0|)`. Hence |y0| divides both terms on the right of the virtual identity, so |y0|=1. Adjacency now forces j to be an old endpoint.

At that endpoint, for every p<=h the noncentral old factors have the valuations of their distances from j. The central old part has strictly higher p-valuation than every other old part (by the choice of e). The old LCM condition implies `v_p(r_j)=v_p((h-1)!)` for every p<=h. In particular `(h-1)!` divides `r_j`, contradiction. This argument concerns the finite bank only, not general representations, and allows arbitrarily many extra divisors multiplying y as long as the menu is finite.

At h=13 even the largest *whole slope* 685170 is less than 12!=479001600. Thus the endpoint hypothesis holds throughout the published tail bank. Closing k=14 by a common-scalar lift would at minimum require adding new endpoint-saturated seed rows, using a non-finite scheme, or abandoning the common scalar restriction. The theorem does not say that adding endpoint rows is sufficient.

## 2. A different lift of the individual slots: the first two moments

Assume the seed row `x_i=r_i(t+i)` has LCM P and `C_i/r_i` is a positive integer, where `C_i=i!(h-1-i)!`. This includes the actual integer divisor bank and permits some rational rows when all the x_i are integral. Set `d_i=abs(y-(t+i))`. Lift to `d_i*x_i` and `h!*y`. Every lifted old part divides the new product: the new slot factorial is `d_i*C_i`, and the other factors on its two sides are divisible in product by that factorial. The new endpoint part divides the product since h! divides P.

Here is the local proof of equality, which does **not** assume that an old prime carrier has maximal moving-factor valuation. Fix p, put `w=v_p(y)`, `a=v_p(P)` and `b=v_p(h!)`. If a=b, the new endpoint gives the full power. Otherwise a>b. Select an old part with valuation a. From the just-proved divisibility of its lift, `v_p(d_i)<=w`. Strict inequality would give `v_p(t+i)=v_p(d_i)`, and hence `a<=v_p(C_i*d_i)<=b` since `C_i*d_i=h!/binom(h,d_i)`. Thus equality holds, and this lifted old part attains `a+w`. This proves the rule at every prime. The slot assumption matters: at h=2,t=3, the unrestricted seed (12,1) has LCM 12 but the right lift (24,1,10) does not have the desired LCM 60.

Let A=sum r_i, D=sum d_i*r_i and Q=sum d_i^2*r_i. The exact new total is `(h!+D)*y - Q` on the right, `(h!+D)*y + Q` on the left. This is a two-moment transfer, not a transfer of the seed sum alone.

For an integral seed to hit a multiple of its new slope S=h!+D one needs Q>=S. Since `Q-D=sum d_i(d_i-1)r_i < h(h-1)*A` for h>=2 and positive coefficients, this requires **A>(h-2)!**. At h=13 even the largest old slope is below this threshold 11!=39916800. More precisely, every published seed has `Q>=A>=45678` and `S-Q>=13!-156*685170>45678`. Choose W to be a common multiple of all new slopes (either orientation). Every residue c with `|c|<45678` modulo W is missed: `0<|c +/- Q|<S`. Thus 91355 explicit signed residue labels are simultaneously excluded, including 1 as in the scalar obstruction. Taking the LCM of the two periods shows that even the union of these two lifts of the existing bank misses a whole progression. This is not a counterexample to Sun's conjecture.

## 3. A uniform finite bridge for all 162 orders; in particular the bounded integer menu has no prefix problem

Set K=k!, J=(k+1)!, and let C be the full 3-primary of J. Define `Nmin = k + sum(q-1)` over full primaries q of K. For **every 14<=k<=175, every integer from Nmin through J/2+C-1 is represented** at start 1 or 2. In particular this interval includes `[2^k-2,(k-1)*k!/2]`. Nmin is the least possible total: K divides every k-factor product, and each part carrying mutually coprime primaries is at least one plus the sum of their individual excesses above 1.

Use m=k or k+1 and M=m!. Given h anchors with LCM M and sum b, cover `[b+k-h, b+M/(m-k+h)!-1]`. Indeed with s=k-h the s descending radices `m,m-1,...,m-s+1` expand each remainder in `[s,M/(m-s)!-1]` as at most s divisors of M (a digit d at prefix weight w divides the still-unconsumed factorial). Split `d*w` into `w` and `(d-1)*w` whenever d>=2; if d=1 and w>1 undo the latest radix and split there; hence exactly s terms can be achieved. This filler and anchor merging are inherited from the local endpoint paper. The new short schedule below avoids needing two spare radix slots even for the smallest orders.

At m=k start with all primary anchors and repeatedly merge the two smallest until two remain, recording every list with at least two entries. At m=k+1 write B,C for the full 2-,3-primaries of J, and use the four two-anchor lists `(B,J/B), (B,J/8), (B,J/4), (C,J/3)`. They all have LCM J. The last reaches J/2+C-1. `a392684_worker_uniform_lift.py` checks for **every** k in the specified range using only integer comparisons on these short lists that Nmin<=2^k-2, that each successive lower endpoint does not exceed the running upper endpoint plus one, and that the maximum is the claimed value. These are complete checks of the finite inequalities in k; no scan over n, modular family, or offset bitset is involved. As extra nonessential tests the same file reconstructs selected witnesses. At k=14 the resulting interval is `[2397,653837184728]`.

For context, any positive integer affine row with `r_i <= (k-1)!` has intercept at most `(k-1)*k!/2`. Therefore a *complete* eventual residue cover by such rows would automatically join this finite bridge throughout the requested range: for n greater than this intercept bound its reconstructed integral start is positive. No such eventual cover is asserted here.
