"""Descend k,k-1,...,k-s+1. Each mixed-radix digit times its prefix is a divisor of k!.
The split operation preserves prefix form, positivity and divisibility. Roots are not claimed.
"""
import math,sys
from sympy import primerange
from a392684_factorial import valuation
from random import Random

def rep(k,n,anchors=None):
    if k<2:return None
    if anchors is None: anchors=[p**valuation(k,p) for p in primerange(2,k+1)]
    assert math.lcm(*anchors)==math.factorial(k)
    s=k-len(anchors);A=sum(anchors);r=n-A;D=math.perm(k,s)
    if r<s or r>=D:return None
    L=[];pre=[1]
    for i in range(s):
        r,d=divmod(r,k-i);pre.append(pre[-1]*(k-i))
        if d:L.append((i,d))
    assert r==0
    while len(L)<s:
        j=next(j for j,(i,d) in enumerate(L) if i or d>1);i,d=L[j]
        if d==1:i-=1;d=k-i
        L[j]=(i,d-1);L.append((i,1))
    parts=anchors+[d*pre[i] for i,d in L];assert len(parts)==k and min(parts)>0 and sum(parts)==n and math.lcm(*parts)==math.factorial(k);return parts

if __name__=='__main__':
    R=Random(392684);num=0
    for k in range(65,601):
        A=sum(p**valuation(k,p) for p in primerange(2,k+1));s=k-sum(1 for _ in primerange(2,k+1));D=math.perm(k,s)
        for n in [A+s,2**k-2,A+D-1]+[R.randrange(A+s,A+D) for _ in range(5)]:assert rep(k,n);num+=1
    print('exact sum/count/lcm tests',num,'k=65..600');print('k=65 consecutive coverage from conjectured endpoint through',sum(p**valuation(65,p) for p in primerange(2,66))+math.perm(65,65-sum(1 for _ in primerange(2,66)))-1)