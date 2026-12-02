"""Explicit k-term representations using divisors of k!, including the exact endpoints.
Binary residual: represent the O(k)-bit difference from 2^k as a sum of powers of 2
at most 2^v_2(k!), then split until exactly k terms are used. Odd multipliers placed
on required prime powers absorb high bits; the construction is only sufficient.
Every emitted positive is independently verified via integers and lcm. Not a main proof.
"""
from math import factorial,lcm
from random import Random
from pathlib import Path
from sympy import primerange
import sys,json

def valuation(k,p):
 a=0
 while k:
  k//=p;a+=k
 return a

def parts(k,n,attempts,seed=0):
 K=factorial(k);v2=valuation(k,2);B=1<<v2;P=[p**valuation(k,p) for p in primerange(3,k+1)];P.sort(reverse=True);rng=Random(seed+71*k+n.bit_length());slots=k-len(P)-1
 if slots<0:return
 for i in range(attempts):
  base=[B,*P];rem=n-sum(base)
  if rem<slots:continue
  # Small multiples of each odd primary supported on the remaining primes can absorb
  # multiples of this primary while preserving its largest prime power in the lcm.
  if i:
   js=list(range(1,len(base)));rng.shuffle(js)
   for j in js:
    if rem<B and rng.randrange(4):continue
    p=base[j];limit=(rem-slots)//p+1; max_shift=min(v2,limit.bit_length()-1)
    if max_shift<1:continue
    shift=max(0,max_shift-rng.choice((0,0,0,1,2,3,4)))
    x=(1<<shift)*p;rem-=x-p;base[j]=x
  s,lo=divmod(rem,B)
  if s+lo.bit_count()>slots or rem<slots:continue
  binary=[B]*s+[1<<j for j in range(v2) if (lo>>j)&1];
  if not binary and slots:continue
  while len(binary)<slots:
   j=max(range(len(binary)),key=binary.__getitem__);d=binary[j];assert d>1;binary[j]=d//2;binary.append(d//2)
  xs=base+binary; assert len(xs)==k and min(xs)>0 and sum(xs)==n and lcm(*xs)==K
  return xs

def main():
 lo,hi,tries=map(int,sys.argv[1:4]);o=Path(f'a392684_factorial_witnesses_{lo}_{hi}_{tries}.json');w={};failed=[]
 for k in range(lo,hi+1):
  n=2**k-2;xs=parts(k,n,tries)
  if xs:w[str(k)]=xs
  else:failed.append(k)
 raw=json.dumps(w,separators=(',',':'));assert not o.exists() or o.read_text()==raw
 if not o.exists():o.write_text(raw)
 print('independently checkable exact-endpoint witnesses',len(w),'of',hi-lo+1,'misses',failed[:250],flush=True)
if __name__=='__main__':main()