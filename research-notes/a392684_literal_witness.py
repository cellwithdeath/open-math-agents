"""Build literal witnesses for independently prescribed large totals (orders 9,10).
DP certifies a discrete row to try, but witness recovery uses a separate meet-in-the-middle
sum/moment search. No prime table or compressed bit set is used to verify the returned parts.
"""
from itertools import product
from math import prod,lcm
import a392684_nine as n9, a392684_ten as n10

def solve(k,n,ss,rs):
    mod=n9 if k==9 else n10
    C=mod.C;opt=mod.opt;cs=[4] if k==9 else [4,5];idx=[i for i in range(k) if i not in cs];hh=(idx[:4],idx[4:])
    for A in ss:
        u,r=divmod(n,A)
        for j in sorted(range(k-1),key=lambda z:abs(2*z-k+1)):
            t=u-j;B=A*j+r
            if t<1:continue
            P=prod(range(t,t+k));owners=[[i for i,c in enumerate(C) if P//(c*(t+i))%p] for p in (2,3,5)]
            for a,b in product(*owners[:2]):
                checks=[None] if k==9 or any(i not in cs for i in owners[2]) else owners[2]
                for c in checks:
                    if k==9:bits=rs[A][a,b] if B%5==4*A%5 else 0
                    else:bits=rs[A][a,b][0 if c is None else c-3][B%5]
                    if not (bits>>(B//5))&1:continue
                    opts=[[d for d in vv if d<=A and (a!=i or C[i]//d%2) and (b!=i or C[i]//d%3) and (c!=i or C[i]//d%5)] for i,vv in enumerate(opt)]
                    halves=[]
                    for ix in hh:
                        dd={}
                        for vs in product(*(opts[i] for i in ix)):
                            total=sum(vs)
                            if total<A:dd[total,sum(i*d for i,d in zip(ix,vs))]=vs
                        halves.append(dd)
                    for vc in product(*(opts[i] for i in cs)):
                        s=A-sum(vc);v=B-sum(i*d for i,d in zip(cs,vc))
                        if s<0 or s%5:continue
                        for (sl,bl),vl in halves[0].items():
                            vr=halves[1].get((s-sl,v-bl))
                            if vr is not None:
                                ds=dict(zip(cs+idx,vc+vl+vr));xs=[ds[i]*(t+i) for i in range(k)]
                                assert len(xs)==k and min(xs)>0 and sum(xs)==n and lcm(*xs)==P
                                return A,t,xs
                    raise AssertionError('compressed DP indicated witness, independent recovery failed')
    raise AssertionError('target not covered')

if __name__=='__main__':
    for k,ss in [(9,[911,1822,3644,7288,5466]),(10,[4567,9134,18268])]:
        mod=n9 if k==9 else n10;rs=mod.compile(ss);per=(3148416 if k==9 else 197294400);base=10**40*per
        offsets=[0,1,4,580,15769812,262948,131188,197294399,3148415,12345789]
        uses=[solve(k,base+z,ss,rs)[0] for z in offsets];print(k,'10 literal witnesses',uses,flush=True)

