"""Cover the affine finite entry range, uniformly for k>=65, by starts 1 and 2."""
from a392684_factorial_bridge import rep as first
from math import factorial,lcm,prod
from itertools import accumulate
from functools import lru_cache
from random import Random
@lru_cache(None)
def second_data(k):
    K=factorial(k+1); B=K&-K; h=K//B; omit={6,10,12,14,15};new=[48,50,63];assert prod(omit)==prod(new)
    R=[u for u in range(2,k+1) if u not in omit]+new+[k+1];assert len(R)==k-2
    prefixes=list(accumulate(R,lambda a,b:a*b));assert prefixes[-1]==K
    for d,F in zip(R,prefixes):assert all(F%i==0 for i in range(1,d))
    W=[K//q for q in prefixes];S=[]
    for anchors in [(B,h),(K,),(K,K//2),(K,K)]:
        A=sum(anchors);S.append((A+k-len(anchors),A+K-1,anchors))
    S.sort();end=3*factorial(k)-1
    for lo,hi,A in S:assert lo<=end+1;end=max(end,hi)
    assert end==3*K-1;return K,R,W,S

def rep(k,n):
 K1=factorial(k)
 if n<3*K1:return 1,first(k,n)
 K,R,W,S=second_data(k)
 for lo,hi,A in S:
    if lo<=n<=hi:
        rem=n-sum(A);entries=[]
        for i,w in enumerate(W):
            q,rem=divmod(rem,w);assert q<R[i]
            if q:entries.append((i,q))
        assert rem==0
        while len(entries)<k-len(A):
            j=next(j for j,(i,q) in enumerate(entries) if W[i]*q>1)
            i,q=entries[j]
            if q==1:i+=1;q=R[i]
            entries[j]=(i,q-1);entries.append((i,1))
        x=[*A,*(W[i]*q for i,q in entries)];return 2,x
 return None,None
if __name__=='__main__':
 rng=Random(39268407);checks=0
 for k in [*range(65,116),125,150,200,256,511]:
    K,R,W,S=second_data(k);bounds=[2**k-2,3*factorial(k)-1,3*factorial(k),3*K-1, K,2*K];bounds.extend(a+b for L,H,A in S for a in (L,H) for b in (-1,0,1) if 2**k-2<=a+b<=3*K-1);bounds.extend(rng.randrange(3*factorial(k),3*K) for _ in range(10))
    for n in set(bounds):
        t,x=rep(k,n);assert len(x)==k and min(x)>0 and sum(x)==n and lcm(*x)==prod(range(t,t+k));checks+=1
 print('PASS direct original statement checks:',checks, 'including joins, exact multiples and top endpoints; two starts suffice up to 3*(k+1)!-1.')
