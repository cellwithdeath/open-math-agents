"""A392684. Uniformly fill the entire base interval needed by affine tail certificates.
Prime-power skeleton + merged radices + anchor-chain and alternating half-K bridges.
"""
from math import factorial as fac,prod,lcm,isqrt
from functools import lru_cache
from itertools import accumulate
from random import Random
from a392684_descending import rep as lowfill
from a392684_factorial import valuation
from sympy import primerange
@lru_cache(None)
def setup(k):
    assert k>=65
    K=fac(k);ps=list(map(int,primerange(2,k+1)));primepowers=set()
    for p in ps:
        q=p
        while q<=k:primepowers.add(q);q*=p
    spare=[x for x in range(2,isqrt(k)+1) if x not in primepowers and x not in (6,10)];pairs=[(6,10),*zip(spare[::2],spare[1::2])];skip={x for y in pairs for x in y}
    radix=[x for x in range(2,k+1) if x not in skip]+[a*b for a,b in pairs];pre=list(accumulate(radix,lambda a,b:a*b));weights=[K//x for x in pre];s=len(radix);e=len(pairs)
    assert pre[-1]==K and s==k-1-e and max(radix)<=k
    A=sorted(p**valuation(k,p) for p in ps);schedule=[]
    while len(A)>=3:
        h=len(A);b=sum(A);schedule.append((b+k-h,b+K//fac(h)-1,tuple(A),False));A=sorted([A[0]*A[1],*A[2:]])
    specials=[tuple(A),*((K,)*w for w in range(1,e+2)),*((K,)*w+(K//2,) for w in range(1,e+1))];schedule.extend((sum(A)+k-len(A),sum(A)+K-1,A,True) for A in specials);schedule.sort(key=lambda z:z[0]);end=schedule[0][0]-1
    for l,h,A,f in schedule:assert l<=end+1 and l<=h,(k,l,h,end);end=max(end,h)
    assert schedule[0][0]<=2**k-2 and end==(e+2)*K-1
    return K,radix,weights,schedule,e

def rep(k,n):
    K,rad,W,sched,e=setup(k)
    for lo,hi,A,high in sched:
        if not lo<=n<=hi:continue
        if not high:return lowfill(k,n,list(A))
        R=n-sum(A);L=[]
        for j,w in enumerate(W):
            v,R=divmod(R,w);assert v<rad[j]
            if v:L.append((j,v))
        assert R==0
        while len(L)<k-len(A):
            j=next(i for i,(a,d) in enumerate(L) if W[a]*d>1);a,d=L[j]
            if d==1:a+=1;d=rad[a]
            L[j]=(a,d-1);L.append((a,1))
        x=list(A)+[W[a]*d for a,d in L];assert len(x)==k and min(x)>0 and sum(x)==n and lcm(*x)==K;return x
    return None
if __name__=='__main__':
 rng=Random(39268406);checks=0
 for k in [*range(65,121),160,210,256,400,625,1024]:
    K,rad,W,sched,e=setup(k);target={2**k-2,(e+2)*K-1};target.update(z for l,h,*_ in sched for z in (l,l+1,h-1,h));target.update(rng.randrange(2**k-2,(e+2)*K) for _ in range(12));target.update(j*K+b for j in range(1,e+2) for b in (-3,-1,0,1,3,k-1))
    for n in target:
        x=rep(k,n);assert x and len(x)==k and sum(x)==n and lcm(*x)==K;checks+=1
 print('PASS',checks,'exact base-interval witnesses; k=65 upper=3*65!-1; k=1024 endpoint multiplier',setup(1024)[-1]+2)
