"""Rebuild both k=8 affine slope rows and their exact meet; ignores any cached gap files."""
from math import comb,factorial,prod,lcm
from functools import lru_cache
from itertools import product
k=8;C=[factorial(i)*factorial(7-i) for i in range(8)];ps=(2,3,5,7);mods=(8,9,25,49);M=prod(mods)
# A prime automatically has a carrier if a legal slot has no extra p-primary in its C_i.
def tables(p,Q):
 out=[]
 for u in range(Q):
    t=u+Q;legal=[i for i,c in enumerate(C) if (comb(t+i-1,i)*comb(t+7,7-i))%p];assert legal
    out.append(0 if any(C[i]%p for i in legal) else sum(1<<i for i in legal))
 return out
maps=[tables(p,q) for p,q in zip(ps,mods)];D=[[d for d in range(1,min(c,526)+1) if c%d==0] for c in C]
# The row of slope A is split after four positions, joining complementary coefficient sums.
@lru_cache(128)
def halves(A,mask,side):
 pos=range(4*side,4*side+4);mx=A-4;dp={(0,0):1}
 for i in pos:
    opts=[(d,sum(1<<j for j,(p,s) in enumerate(zip(ps,mask)) if s>>i&1 and (C[i]//d)%p)) for d in D[i] if d<=mx-3];new={}
    for (v,m),bits in dp.items():
     for d,m0 in opts:
        s=v+d
        if s+(max(pos)-i)>mx:break
        key=(s,m|m0);new[key]=new.get(key,0)|(bits<<(i*d))
    dp=new
 out={}
 for (s,m),bits in dp.items():out.setdefault(s,[]).append((m,bits))
 return out

@lru_cache(65536)
def rowbits(A,signature):
 # A small crop to one exact interval could also be used; this encoding retains every moment.
 full=sum(1<<j for j,x in enumerate(signature) if x);ll=tuple(x&15 for x in signature);rr=tuple(x&240 for x in signature)
 L=halves(A,ll,0);R=halves(A,rr,1);out=0
 for s,lv in L.items():
    for a,x in lv:
      for b,y in R.get(A-s,()):
        if (a|b)!=full:continue
        # Minkowski sum of exact moment supports, shifting the denser one.
        xx,yy=(x,y) if x.bit_count()<=y.bit_count() else (y,x)
        while xx:
            d=xx&-xx;out|=yy<<(d.bit_length()-1);xx-=d
 return out

def sig(t):return tuple(m[t%q] for m,q in zip(maps,mods))

def run():
 assert __debug__ and all(q>=8 and q%p==0 and q//p<8 for p,q in zip(ps,mods));A=263;miss=[];mask=(1<<A)-1
 for u in range(M):
    have=0
    for j in (3,2,4,1,5,0,6):
        have|=rowbits(A,sig(u-j))>>(j*A)
        if have&mask==mask:break
    b=mask&~have
    while b:
        d=b&-b;miss.append(A*u+d.bit_length()-1);b-=d
 assert len(miss)==794;print('first pass',len(miss),'of',M*A,flush=True)
 for n in (m+v*M*A for v in (0,1) for m in miss):
    u,r=divmod(n,2*A);assert any((rowbits(2*A,sig(u-j))>>(2*A*j+r))&1 for j in (3,2,4,1,5,0,6))
 # Descending-radix filler, anchors carrying 8!, as in the low-order proof.
 iv=[]
 for anchors in ((128,9,5,7),(128,315)):
    assert lcm(*anchors)==factorial(8);iv.append((sum(anchors)+8-len(anchors),sum(anchors)+factorial(8)//factorial(len(anchors))-1))
 assert iv[0][0]==153 and iv[0][1]+1>=iv[1][0] and iv[1][1]>=7*526-28
 print('PASS k=8: 1588 lifts, zero gaps, common period',526*M,'finite prefix',iv)
if __name__=='__main__':run()
