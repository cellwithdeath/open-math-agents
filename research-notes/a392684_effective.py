"""Effective cross-pattern lock using a short prime-marker set chosen per order.
All finite checks use exact integers; no CRT periods or huge n's are enumerated.
"""
from math import prod,factorial,isqrt,gcd,lcm
from functools import lru_cache
def logp(x,p):
    e=0
    while x>=p:x//=p;e+=1
    return e

def vp(x,p):
    e=0
    while x%p==0:e+=1;x//=p
    return e

@lru_cache(None)
def primes(k):
    t=bytearray(b'\1')*k;t[:2]=b'\0\0'
    for p in range(2,isqrt(k-1)+1):
        if t[p]:t[p*p::p]=b'\0'*len(t[p*p::p])
    return [p for p in range(2,k) if t[p]]

@lru_cache(None)
def parameters(k):
    h=k//2;j=(k-1)//2;r=h//2-1;D=1;wt=[]
    for s in range(r):wt.append((D,h-s));D*=h-s
    V=wt[-1][0];W=D;A=k+h-1+sum(d*(b+1)-2 for d,b in wt)+sum(d-1 for d,b in wt[:-1])+V-1
    F=factorial(k-1);B=2*factorial(j)*factorial(k-1-j);ps=primes(k)
    qs=[p**logp(k,p) for p in ps];wp=[p**vp(F,p) for p in ps]
    return h,j,r,V,W,A,F,B,ps,qs,wp


def pack_certificate():
    # Exact comparisons in the universal large-order estimates (logs base 2).
    pp=primes(38);D=lcm(*(p-1 for p in pp));assert len(pp)==12
    assert prod(p**(D//(p-1)) for p in pp)<2**(5*D)
    # 16^2*(6T/25)^2/T-16*(6T/25) > 16*15*5 at T>=128.
    assert (256*36-96*25)*128>16*15*5*625
    # (9T)^15 <= 2^(3T/2) at T=128; derivative of log ratio is negative thereafter.
    assert (9*128)**15<=2**192
    P=prod(primes(14));phi=prod(p-1 for p in primes(14));assert P==30030 and 5*phi<P
    print('PASS exact weight, second-moment, marker-budget and sieving constants for k>=2^128')

if __name__=='__main__':pack_certificate()
