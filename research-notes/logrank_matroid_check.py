"""Offline finite checks of the MATROID log-rank candidate (Python >=3.10).

No dependencies, candidate imports, random matroid oracle, or writes. Run with
python -B logrank_matroid_check.py; an unmet check raises even under python -O.
Ground sets, bases, subsets of the basis list (truth tables), and local letter
sets are all bit masks; the corresponding universe is explicit at each use.
"""
from collections import defaultdict
from fractions import Fraction
from functools import lru_cache
from itertools import combinations, product
from math import comb, gcd, lcm
from random import Random


def check(ok, why):
    if not ok:
        raise AssertionError(why)


def bits(s):
    while s:
        b = s & -s
        yield b
        s ^= b


def indices(s):
    return (b.bit_length() - 1 for b in bits(s))


def submasks(s):
    a = s
    while a:
        yield a
        a = (a - 1) & s


def full(n):
    return (1 << n) - 1


def table(values):
    return sum(1 << i for i, v in enumerate(values) if v)


def same(label, actual, expected):
    if actual != expected:
        raise AssertionError(f'{label}: extra={sorted(actual-expected)[:4]}, '
                             f'missing={sorted(expected-actual)[:4]} (base-index masks)')


def bases_uniform(n, k):
    return tuple(b for b in range(1 << n) if b.bit_count() == k)


def matroid(n, bases):
    bb = set(bases)
    if not bb or any(b < 0 or b > full(n) for b in bb) or len({b.bit_count() for b in bb}) != 1:
        return False
    return all(any((a ^ e ^ f) in bb for f in bits(b & ~a))
               for a in bb for b in bb for e in bits(a & ~b))


def direct(left, n_left, right):
    return tuple(sorted(a | (b << n_left) for a in left for b in right))


def two_sum(left, right, port):
    # The input matroids have been labelled to share exactly this one element.
    p = 1 << port
    for family in (left, right):
        check({bool(b & p) for b in family} == {False, True}, 'degenerate gluing port')
    return tuple(sorted({(a | b) ^ p for a in left for b in right if (a ^ b) & p}))


def relabel(bases, labels):
    return tuple(sum(1 << labels[i] for i in indices(b)) for b in bases)


def k4():
    # Graph oracle: accept triples connecting all four vertices (not a uniform oracle).
    edges = list(combinations(range(4), 2))
    out = []
    for mask in bases_uniform(6, 3):
        seen = {0}
        for _ in range(3):
            for i in indices(mask):
                u, v = edges[i]
                if u in seen or v in seen:
                    seen.update((u, v))
        if len(seen) == 4:
            out.append(mask)
    return tuple(out)


def mixed(r_bases, k):
    # S=U(3,4) centre (0,1,a,b); P=U(1,4) leaf (2,3,4,a);
    # R leaf (5,...,n-1,b) is U(2,4) or graphic M(K4).
    n = 5 + k - 1
    a, b = n, n+1
    s = relabel(bases_uniform(4, 3), [0, 1, a, b])
    p = relabel(bases_uniform(4, 1), [2, 3, 4, a])
    r = relabel(r_bases, [*range(5, n), b])
    return n, two_sum(two_sum(s, p, a), r, b)


def geometry(n, bb):
    E = full(n)
    rho = [max((s & b).bit_count() for b in bb) for s in range(E+1)]
    lam = [rho[s] + rho[E ^ s] - rho[E] for s in range(E+1)]
    zeros = [s for s in range(1, E+1) if lam[s] == 0]
    components = [s for s in zeros if not any(t != s and (t & s) == t for t in zeros)]
    check(sum(components) == E and sum(s.bit_count() for s in components) == n, 'components')
    # Count unoriented, proper 2-separations of connected inputs, not singletons.
    seps = [s for s in range(E+1) if lam[s] == 1 and s < (E ^ s)
            and min(s.bit_count(), (E ^ s).bit_count()) >= 2] if len(components) == 1 else []
    cross = [(s,t) for s,t in combinations(seps,2) if (s&t) and (s&~t) and (t&~s) and (E & ~(s|t))]
    return components, lam, seps, cross


def rref(a):
    a = [list(map(Fraction, row)) for row in a]
    piv = []
    for j in range(len(a[0])):
        i = len(piv)
        k = next((k for k in range(i, len(a)) if a[k][j]), None)
        if k is None:
            continue
        a[i], a[k] = a[k], a[i]
        v = a[i][j]
        a[i] = [x / v for x in a[i]]
        for k, row in enumerate(a):
            if k != i and row[j]:
                v = row[j]
                a[k] = [x-v*y for x,y in zip(row,a[i])]
        piv.append(j)
        if len(piv) == len(a):
            break
    return piv, a[:len(piv)]


def interpolate(n, bb):
    # Pivot columns of [1; incidence] form an affine frame. In its RREF the
    # other columns are exactly the unique barycentric coordinates in that frame.
    lift = [(1, *[(b >> i) & 1 for i in range(n)]) for b in bb]
    frame, rows = rref(zip(*lift))
    coords = []
    for i, z in enumerate(zip(*rows)):
        den = lcm(*(x.denominator for x in z))
        v = [int(den*x) for x in z]
        check(all(sum(a*lift[j][t] for a,j in zip(v,frame)) == den*target
                  for t,target in enumerate(lift[i])), 'affine coordinate reconstruction')
        coords.append((den, v))
    answer = set()
    for labels in range(1 << len(frame)):
        pos = tuple(indices(labels))
        col = 0
        for i,(den,v) in enumerate(coords):
            num = sum(v[j] for j in pos)
            if num not in (0, den):
                break
            col |= int(num == den) << i
        else:
            answer.add(col)
    return frame, answer


def count_queries(n, bb, lam, components):
    ones = full(len(bb))
    ans = {0, ones}
    for s in range(1 << n):
        values = [(s & b).bit_count() for b in bb]
        low, high = min(values), max(values)
        check(high-low == lam[s], 'count width vs connectivity')
        if high-low == 1:
            active = [c for c in components if len({(s & c & b).bit_count() for b in bb}) > 1]
            check(len(active) == 1, 'multiple active direct-sum factors')
            # Use only the positive count orientation. The complement must arise on its own.
            ans.add(table(x-low for x in values))
    return ans


@lru_cache(None)
def ordered_bell(n):
    return sum(comb(n,k)*ordered_bell(n-k) for k in range(1,n+1)) if n else 1


def face_queries(n, bb):
    # All ordered partitions, not just permutations or binary weights. Pick a
    # top tied block, retain ALL surviving bases maximizing its cardinality,
    # then recurse on unused elements. Greedy for a matroid makes this the
    # exposed family for any weights of this order. It is also the argmax for
    # superincreasing block weights. Merge equal states but count every path.
    # No affine columns, connectivity values, or width-one filter enter here.
    E, all_rows = full(n), full(len(bb))
    buckets = [()]
    for block in range(1, E+1):
        by_score = defaultdict(int)
        for i,b in enumerate(bb):
            by_score[(b & block).bit_count()] |= 1 << i
        buckets.append(tuple(by_score[s] for s in sorted(by_score, reverse=True)))
    states = [defaultdict(int) for _ in range(E+1)]
    states[E][all_rows] = 1
    for rem in range(E, 0, -1):
        for block in submasks(rem):
            dest = states[rem ^ block]
            levels = buckets[block]
            for face, paths in states[rem].items():
                for level in levels:
                    new = face & level
                    if new:
                        dest[new] += paths
                        break
        states[rem].clear()
    paths = sum(states[0].values())
    check(paths == ordered_bell(n), 'weak weight orders omitted or repeated')
    faces = set(states[0]) | {0}  # adjoin empty face; whole from the one-block order
    check(all_rows in faces and all(1 << i in faces for i in range(len(bb))), 'face extremes')
    return {f for f in faces if all_rows ^ f in faces}, len(faces), paths


def midpoint_queries(bb):
    # Directly enumerate all 2^|bases| colorings, without an affine frame or faces.
    # A pair sum of incidence vectors is encoded without carry by (AND, OR).
    pairs = defaultdict(list)
    for i,b in enumerate(bb):
        for j in range(i+1,len(bb)):
            pairs[b & bb[j], b | bb[j]].append((1 << i) | (1 << j))
    # Repeated-endpoint midpoints are unique and give no constraints.
    tests = [(v[0], w) for v in pairs.values() for w in v[1:]]
    return {q for q in range(1 << len(bb)) if all((q&a).bit_count() == (q&b).bit_count()
                                                    for a,b in tests)}


def real_rank(columns, nr):
    # Rational rank computed by integer row operations on the transposed matrix.
    # Independent of the interpolation RREF. Divide out integer content for size.
    echelon = {}
    for col in columns:
        v = [(col >> i) & 1 for i in range(nr)]
        for j in range(nr):
            if not v[j]:
                continue
            u = echelon.get(j)
            if u is None:
                echelon[j] = v
                break
            a, b = u[j], v[j]
            v = [a*x-b*y for x,y in zip(v,u)]
            g = gcd(*v)
            if g > 1:
                v = [x//g for x in v]
    return len(echelon)


def validate(name, n, bb, kind=None, verbose=True):
    bb = tuple(sorted(bb))
    check(len(set(bb)) == len(bb) and matroid(n,bb), f'{name}: basis exchange')
    comps, lam, seps, cross = geometry(n, bb)
    if kind == '3-connected':
        check(n >= 4 and len(comps) == 1 and not seps, f'{name}: not 3-connected')
    elif kind == 'direct':
        check(len(comps) > 1, f'{name}: not disconnected')
    elif kind == '2-sum' or kind == 'mixed':
        check(len(comps) == 1 and seps, f'{name}: missing proper separation')
        if kind == 'mixed':
            check(cross, f'{name}: no crossing proper 2-separations')
    frame, aff = interpolate(n, bb)
    sat_rank = real_rank(sorted(aff), len(bb))
    check(len(frame) == n-len(comps)+1 == sat_rank, f'{name}: saturated rank')
    same(name+' width vs affine', count_queries(n,bb,lam,comps), aff)
    fq, nf, paths = face_queries(n,bb)
    same(name+' complementary faces vs affine', fq, aff)
    mid = len(bb) <= 16
    if mid:
        same(name+' midpoint vs affine', midpoint_queries(bb), aff)
    if verbose:
        print(f'{name}: n={n} rM={bb[0].bit_count()} bases={len(bb)} components={len(comps)} '
              f'd={len(frame)-1} rank(W)={sat_rank} frame_labels={1<<len(frame)} '
              f'affine=width+const=two_faces={len(aff)} faces(incl.empty)={nf} '
              f'weak_orders={paths} midpoint_colorings={1<<len(bb) if mid else "skip"} '
              f'proper_splits={len(seps) if len(comps)==1 else "n/a"} crossing_pairs={len(cross) if len(comps)==1 else "n/a"}')
    return bb, aff, frame

@lru_cache(None)
def local_partition(k, patterns):
    """Exact bp on a small alphabet; also return a verified optimal partition.

    A minimum partition never needs two rectangles with identical row sets:
    merge their disjoint column sets. Choose candidate row subsets in order of
    dictionary size and require each column to be a DISJOINT union of them.
    """
    options = sorted({s for pat in patterns for s in submasks(pat)})
    for h in range(min(k,len(patterns))+1):
        for selected in combinations(options,h):
            expr = {0: 0}
            for i,s in enumerate(selected):
                expr.update({t | s: w | (1 << i) for t,w in expr.items() if not t & s})
            if all(pat in expr for pat in patterns):
                rect = tuple((s, tuple(pat for pat in patterns if expr[pat] & (1 << i)))
                             for i,s in enumerate(selected))
                for pat in patterns:
                    for j in range(k):
                        check(sum((s >> j) & 1 for s,cols in rect if pat in cols) == (pat >> j) & 1,
                              'local partition multiplicity')
                return rect
    raise AssertionError('even the local row partition failed')


def certify_rectangles(name, rects, queries, nr):
    # Check integer multiplicity at every cell, zero cells included.
    for q in queries:
        sides = [rows for rows,cols in rects if q in cols]
        for i in range(nr):
            check(sum((rows >> i) & 1 for rows in sides) == (q >> i) & 1,
                  f'{name}: rectangle multiplicity for basis {i}, column {q:#x}')
    return len(rects)


def local_validation(name, n, bb, aff, frame, r_bases):
    nr = len(bb)
    kk = n-4  # number of R ports, including its gluing marker
    rk = r_bases[0].bit_count()
    E, W = full(n), full(nr)
    pa, rb = 0b11100, E ^ 0b11111
    shores = [1 << i for i in range(n)] + [pa,rb]
    s_flags, p_flags = [0,1,n,n+1], [2,3,4,n]
    s_parts, p_parts = [1,2,pa,rb], [4,8,16,E ^ pa]
    check(sum(s_parts)==E and sum(p_parts)==E, 'flag shores')
    def counts(s):
        return [(s & b).bit_count() for b in bb]
    def union(parts,h):
        return sum(parts[i] for i in indices(h))

    # Recover local bases only from physical elements and ranks, not from the
    # gluing choices that generated the row list. Group letters are Alice inputs.
    alphabet = [2]*(n+2) + [4,4]
    sg, pg = n+2, n+3
    letters = [[] for _ in alphabet]
    seen_s, seen_p, seen_r = set(), set(), set()
    for base in bb:
        pr, rr = (base >> 2) & 7, base >> 5
        vp, vr = 1-pr.bit_count(), rk-rr.bit_count()
        check(vp in (0,1) and vr in (0,1), 'invalid branch occupation')
        va, vb = 1-vp, 1-vr
        s = (base & 3) | (va << 2) | (vb << 3)
        p, r = pr | (vp << 3), rr | (vr << (kk-1))
        check(s.bit_count()==3 and p.bit_count()==1 and r in r_bases, 'invalid local basis')
        seen_s.add(s); seen_p.add(p); seen_r.add(r)
        ext = base | (va << n) | (vb << (n+1))
        for g in range(n+2):
            letters[g].append((ext >> g) & 1)
        letters[sg].append((15 ^ s).bit_length()-1)
        letters[pg].append(p.bit_length()-1)
    same('S surjectivity', seen_s, set(bases_uniform(4,3)))
    same('P surjectivity', seen_p, set(bases_uniform(4,1)))
    same('R surjectivity', seen_r, set(r_bases))
    for g,k in enumerate(alphabet):
        check(set(letters[g]) == set(range(k)), 'unused alphabet letter')
    local_rows = [[table(x==i for x in col) for i in range(k)] for k,col in zip(alphabet,letters)]
    literals = [s for two in local_rows[:n+2] for s in two]  # 2*g+polarity
    routing, expressions, compressed = {}, {}, {}

    def register(q, g, h, expr, owner=None):
        check(q not in routing, f'duplicate canonical descriptor: {g},{h}')
        routing[q], expressions[q] = (g,h), expr
        compressed[q] = owner if owner is not None else (g,h)
        for i in range(nr):
            result = h if g is None else (h >> letters[g][i]) & 1
            check(result == (q >> i) & 1, f'{name}: selector entry {i},{g},{h}')

    register(0,None,0,[]); register(W,None,1,[0,1])
    for g,shore in enumerate(shores):
        c = counts(shore)
        lo = rk-1 if g == n+1 else 0
        check(min(c)==lo and max(c)==lo+1, 'incorrect branch rank offset')
        upper = table(z-lo for z in c)
        for v,q in enumerate((W ^ upper,upper)):
            owner = None
            if g in s_flags:
                port = 1 << s_flags.index(g)
                owner = (sg, (15 ^ port) if v else port)  # omitted port
            elif g in p_flags:  # shared S/P edge already assigned to S
                port = 1 << p_flags.index(g)
                owner = (pg, port if v else (15 ^ port))
            register(q,g,1 << v,[2*g+v],owner)
    for g,flags,parts in [(sg,s_flags,s_parts),(pg,p_flags,p_parts)]:
        for h in bases_uniform(4,2):  # singleton/complement treated as an edge above
            c = counts(union(parts,h))
            check(max(c)-min(c)==1, 'non-edge selector shore has wrong width')
            q = table(max(c)-x for x in c) if g==sg else table(x-min(c) for x in c)
            # S chooses the missing flag; P chooses the present flag. The P
            # endpoint of a virtual edge uses the opposite central bit.
            expr = [2*flags[i]+int(g==pg and i!=3) for i in indices(h)]
            register(q,g,h,expr)
    same(name+' local dictionary vs interpolated columns', set(routing), aff)

    # Strong saturated protocol, using torso-owned selectors rather than the
    # separate bit group routing below. Both constants join the circuit group.
    d = len(frame)-1
    check(d > 0 and any(g == sg for g,_ in compressed.values()), 'positive d, active owner required')
    compressed[0], compressed[W] = (sg,0), (sg,full(alphabet[sg]))
    groups = {g for g,_ in compressed.values()}
    letter_width = {g:(alphabet[g]-1).bit_length() for g in groups}
    budget = sum(1 << k for k in letter_width.values())
    L = (budget-1).bit_length()
    check(budget <= 4*d, 'rounded alphabet budget')

    def binary(i, width):
        check(0 <= i < 1 << width, 'codeword overflow')
        return format(i, f'0{width}b') if width else ''

    # Canonical binary prefix codes sorted by (length, group ID). Unused
    # Kraft mass is not a transcript. Retain the inverse codebook for Alice.
    lengths = {g:L-letter_width[g] for g in groups}
    code, nxt, prev = {}, 0, 0
    for g in sorted(groups, key=lambda g:(lengths[g],g)):
        width = lengths[g]
        nxt <<= width-prev
        code[g] = binary(nxt,width)
        nxt, prev = nxt+1, width
    decode = {word:g for g,word in code.items()}
    check(len(decode)==len(code) and not any(w[:i] in decode for w in decode for i in range(len(w))),
          'group code is not prefix-free')

    # Execute Bob -> Alice -> Bob on the full product. The reference truth
    # table is used only AFTER the parties have generated the output bit.
    leaves = {}  # physical bit string -> [row mask, column mask, observed cell count]
    for j,q in enumerate(sorted(aff)):
        g,h = compressed[q]
        first = code[g]
        alice_g = decode[first]
        for i in range(nr):
            reply = binary(letters[alice_g][i],letter_width[alice_g])
            letter = int(reply,2) if reply else 0
            check(letter < alphabet[g], 'Bob decoded unused letter')
            out = (h >> letter) & 1
            check(out == (q >> i) & 1, f'{name}: strong protocol at basis {i}, query {q:#x}')
            rows_cols_count = leaves.setdefault(first+reply+str(out),[0,0,0])
            rows_cols_count[0] |= 1 << i
            rows_cols_count[1] |= 1 << j
            rows_cols_count[2] += 1
    # Cell uniqueness is by the enumeration above. Product-size equality
    # proves each observed transcript is the entire Cartesian rectangle.
    check(all(count == rows.bit_count()*cols.bit_count() for rows,cols,count in leaves.values()),
          'nonrectangular transcript')
    check(sum(t[2] for t in leaves.values()) == nr*len(aff), 'transcript coverage')
    depth = max(map(len,leaves))
    positive = sum(w.endswith('1') for w in leaves)
    check(all(len(w) == L+1 for w in leaves) and depth <= (d-1).bit_length()+3, 'depth bound')
    check(len(leaves) <= 8*d and positive <= 4*d, 'leaf bounds')
    print(f'  strong protocol: entries={nr*len(aff)} active_groups={len(groups)} '
          f'rounded_budget={budget} L={L} depth={depth}<={(d-1).bit_length()+3} '
          f'nonempty_leaves={len(leaves)}<={8*d} one_leaves={positive}<={4*d}')

    raw = [(rows,{q for q,expr in expressions.items() if i in expr}) for i,rows in enumerate(literals)]
    raw_size = certify_rectangles('two-polarity dictionary',raw,aff,nr)
    check(raw_size == 2*(n+3-1) <= 4*(n-1), 'literal dictionary size bound')
    packed = []
    for g,k in enumerate(alphabet):
        for i in range(k):
            cols = {q for q,(u,h) in compressed.items() if u == g and h & (1 << i)}
            if cols:
                packed.append((local_rows[g][i],cols))
    tight = certify_rectangles('torso-owned selectors',packed,aff,nr)
    check(len(frame) <= tight == positive <= 4*(n-2) <= 4*d, 'saturated partition bound')

    # Exhaust all subfamilies of ONE representative per group; supplement with
    # all 0/1/2-column families, all local families, the saturated family, and
    # fixed-seed deletions at several densities (not all 2^|Q| subfamilies).
    qs = sorted(aff)
    qid = {q:i for i,q in enumerate(qs)}
    by_group = [[q for q in qs if routing[q][0]==g] for g in range(len(alphabet))]
    reps = [1 << qid[gr[0]] for gr in by_group]
    trials = {0}
    for rep in reps:
        trials |= {s | rep for s in trials}
    trials.update(1 << i for i in range(len(qs)))
    trials.update((1 << i) | (1 << j) for i,j in combinations(range(len(qs)),2))
    for gr in by_group:
        trials.update(submasks(sum(1 << qid[q] for q in gr)))
    rng = Random(2047+n)
    for p in (0.08,0.25,0.5,0.75,0.95):
        trials.update(table(rng.random()<p for _ in qs) for _ in range(64))
    saturated = full(len(qs)); trials.add(saturated)
    # Restrict to the already-verified affine frame: evaluation on the remaining
    # bases is a fixed linear combination of frame evaluations for EVERY column.
    projections = {q:table(q & (1<<i) for i in frame) for q in qs}
    @lru_cache(None)
    def local_cost(k,hs):
        return real_rank(hs,k), local_partition(k,hs)
    worst_m, worst_sum = Fraction(), Fraction()
    for trial in sorted(trials):
        family = [qs[i] for i in indices(trial)]
        cs = [projections[q] for q in family]
        r = real_rank(cs,len(frame))
        R = r-1 if W in family else real_rank([*cs,full(len(frame))],len(frame))-1
        buckets = defaultdict(list)
        for q in family:
            g,h = routing[q]
            if g is not None:
                buckets[g].append(h)
        m, rank_sum, bp_sum = len(buckets), 0, 0
        for g,hs in buckets.items():
            rank,rect = local_cost(alphabet[g],tuple(sorted(hs)))
            rank_sum += rank; bp_sum += len(rect)
        check((not m or m <= 2*R-1) and rank_sum <= 5*r, 'selected-rank routing/local bound')
        # Group columns are disjoint; every local optimum lifts via Alice's letters.
        cert_size = bp_sum + int(W in family)
        check(r <= cert_size <= 1+2*r*max(alphabet), 'selected local partition bounds')
        if r:
            worst_m = max(worst_m,Fraction(m,r)); worst_sum = max(worst_sum,Fraction(rank_sum,r))
        if trial == saturated:
            lifted = [(W,{W})]
            for g,hs in buckets.items():
                for a,patterns in local_cost(alphabet[g],tuple(sorted(hs)))[1]:
                    rows = table(a & (1 << x) for x in letters[g])
                    cols = {q for q in by_group[g] if routing[q][1] in patterns}
                    lifted.append((rows,cols))
            check(certify_rectangles('lifted optimal local partitions',lifted,qs,nr)==cert_size, 'lift size')
            # Fixed-length Bob group code incl. constants, then Alice letter,
            # then Bob's public output. register() checked every decoded entry.
            cost = m.bit_length() + (max(alphabet)-1).bit_length()+1
            check(cost <= (2*r).bit_length()+(max(alphabet)-1).bit_length()+1, 'protocol cost')
            print(f'  saturated: groups={m} local_rank_sum={rank_sum} actual_rank={r} '
                  f'sum_local_bp={bp_sum} lifted_rects={cert_size} separate_group_protocol_bits<={cost}')
    print(f'  {name}: {nr}x{len(aff)}={nr*len(aff)} selector entries; literal_rects={raw_size}, '
          f'torso_owned_rects={tight} <= 4d={4*d}; '
          f'crossing shores=0x3/0x1d corners={[list(indices(s)) for s in (1,2,pa,rb)]}')
    print(f'  selected-column families={len(trials)} (incl. all {1<<len(reps)} representative subsets); '
          f'max m/r={worst_m}, max sum_local_rank/r={worst_sum} (r>0)')
    return nr*len(aff), len(trials)


def all_small():
    sizes = []
    for n in range(6):
        count = 0
        for k in range(n+1):
            candidates = bases_uniform(n,k)
            for selected in range(1,1 << len(candidates)):
                bb = tuple(candidates[i] for i in indices(selected))
                if matroid(n,bb):
                    validate(f'labelled({n},{k},{selected:#x})',n,bb,verbose=False)
                    count += 1
        sizes.append(count)
    check(sizes == [1,2,5,16,68,406], f'labelled counts {sizes}')
    print(f'All labelled matroids n=0..5: {sizes} ({sum(sizes)} total); '
          'affine/width/two faces/midpoints and saturated ranks agree for every one.')
    return sum(sizes)


def main():
    small = all_small()
    graphic = k4()
    # The seven nonzero GF(2)^3 vectors labelled by 1,...,7. Three distinct
    # vectors are dependent exactly when their XOR is zero.
    fano = tuple(b for b in bases_uniform(7,3) if (lambda x,y,z: x^y^z)(*(i+1 for i in indices(b))))
    # Vamos rank-4 bases: exclude five unions of two of the four marked pairs.
    a,b,c,d = 3,12,48,192
    vamos = tuple(x for x in bases_uniform(8,4) if x not in (a|b,a|c,a|d,b|c,b|d))
    u24 = bases_uniform(4,2)
    two = two_sum(relabel(u24,[0,1,2,6]),relabel(u24,[3,4,5,6]),6)
    # U(2,4) + U(1,2) + loop + coloop (keep both fixed coordinates).
    fixed = direct(direct(u24,4,bases_uniform(2,1)),6,(2,))
    cases = [('U(1,7)',7,bases_uniform(7,1),'2-sum'),
             ('U(6,7)',7,bases_uniform(7,6),'2-sum'),
             ('U(3,6)',6,bases_uniform(6,3),'3-connected'),
             ('M(K4)',6,graphic,'3-connected'),('Fano',7,fano,'3-connected'),
             ('dual Fano',7,tuple(127^x for x in fano),'3-connected'),
             ('Vamos',8,vamos,'3-connected'),('U24 2-sum U24',6,two,'2-sum'),
             ('U13 + U23',6,direct(bases_uniform(3,1),3,bases_uniform(3,2)),'direct'),
             ('U24 + U12 + loop + coloop',8,fixed,'direct')]
    tested = entries = trials = 0
    for name,n,bb,kind in cases:
        validate(name,n,bb,kind)
        tested += 1
    for label,k,leaf in [('U24',4,u24),('K4',6,graphic)]:
        name = 'mixed S-P-'+label
        n,bb = mixed(leaf,k)
        bb,aff,frame = validate(name,n,bb,'mixed')
        got, cnt = local_validation(name,n,bb,aff,frame,leaf)
        entries += got; trials += cnt; tested += 1
    print(f'PASS: {small} exhaustive labelled + {tested} named cases; {entries} mixed dictionary cells; '
          f'{trials} selected-family checks across the two mixed trees.')
    print('Limits: finite cases only; midpoints exhaustive only for <=16 bases. Hand-specified trees, '
          'not a decomposition finder. Selected-family tests are not all column subsets. Global bp and '
          'minimum deterministic protocol depth not optimized; no proof for arbitrary matroids or log-rank.')


if __name__ == '__main__':
    main()
