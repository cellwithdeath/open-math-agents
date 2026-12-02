"""Standalone exact k=14 certificate. No imports from project, no caches, no writes.
Run with ordinary CPython >=3.10, without -O. All ranges and integers are exact.
"""
from math import factorial, prod, gcd, lcm
from itertools import product
from time import monotonic
H=4200
C=tuple(factorial(i)*factorial(13-i) for i in range(14))
FINE=(3,4,5,8,9,10); COARSE=(0,1,2,6,7,11,12,13)
PS=(2,3,5,7,11,13)

def divisors(c):
    ds=[1]
    for p in PS:
        q=1;old=ds[:]
        while c%p==0:
            c//=p;q*=p;ds.extend(d*q for d in old)
    assert c==1
    return sorted(ds)
D=[divisors(c) for c in C]

def fine(t):
    ds={i:[d for d in D[i] if d<H and all((t+i)%p or C[i]//d%p for p in (5,7))] for i in FINE}
    assert all(C[i]%11 and C[i]%13 for i in FINE)
    def triples(i):
        for x,y in product(ds[i],ds[i+1]):
            s=x+y
            for z in ds[i+2]:
                if s+z>=H:break
                yield s+z,y+2*z
    # Half moments are 3s+y+2z and 8(H-s)+v+2w.
    right=[0]*(H+1)
    for a,b in triples(8):right[a]|=1<<b
    # Pack with the common 3H translation removed, to keep temporaries small.
    for a,b in enumerate(right):right[a]=b<<(5*a)
    bits=0
    for a,b in triples(3):bits|=right[H-a]<<b
    mask=(1<<(5*H))-1
    assert ((bits>>H)&mask)==mask, ('fine gap',t)

def genhalf(pos,opts,K):
    out=[{} for _ in range(K+1)]
    for packed in product(*(opts[i] for i in pos)):
        s=sum(x[0] for x in packed)
        if s>K:continue
        m=sum(x[1] for x in packed);flags=sum(x[2] for x in packed)
        out[s].setdefault(flags,[]).append(m)
    return out

def coarse(k):
    K=k-1; opts={}
    for i in COARSE:
        opts[i]=[]
        for d in D[i]:
            if d%H or d//H>K or any(C[i]//d%p==0 for p in PS[2:]):continue
            s=d//H;v=C[i]//d
            flags=((int(v%2!=0)<<i)|(int(v%3!=0)<<(i+14)))
            opts[i].append((s,i*s,flags))
    L=genhalf(COARSE[:4],opts,K);R=genhalf(COARSE[4:],opts,K); raw={};width=(13*K+8)//8
    for s,lhs in enumerate(L):
        for a,xs in lhs.items():
            for b,ys in R[K-s].items():
                f=a|b
                if not(f&16383 and f>>14):continue
                if f not in raw:raw[f]=bytearray(width)
                buf=raw[f]
                for x in xs:
                    for y in ys:
                        m=x+y;buf[m>>3]|=1<<(m&7)
    return [(f&16383,f>>14,int.from_bytes(buf,'little')) for f,buf in raw.items()]

def tab(p,t):
    P=prod(range(t,t+14));return sum(1<<i for i,c in enumerate(C) if P//((t+i)*c)%p)

def survivors(k):
    rows=coarse(k); bank=[];allbits=(1<<k)-1
    for t in range(432,864):
        a,b=tab(2,t),tab(3,t);v=0
        for x,y,z in rows:
            if a&x and b&y:v|=z
        bank.append((v<<4)|(v<<5)|(v<<6)|(v<<7)|(v<<8))
    gaps=[]
    for u in range(432):
        v=0
        for j in range(13):v|=bank[(u-j)%432]>>(j*k)
        gaps.append(allbits&~v)
    return sum(x<<(k*i) for i,x in enumerate(gaps))

def fold(x,w):
    mask=(1<<w)-1;s=0
    while x:s|=x&mask;x>>=w
    return s

def prefix():
    fact=factorial(14)
    iv=[]
    for Z in [(2048,243,25,49,11,13),(2048,243,25,49,143)]:
        assert lcm(*Z)==fact;iv.append((sum(Z)+14-len(Z),sum(Z)+fact//factorial(len(Z))-1))
    assert iv[0][0]==2397 and iv[1][0]<=iv[0][1]+1 and iv[1][1]>=13*H*8064
    return iv

def main():
    if not __debug__:raise SystemExit('assertions required')
    start=monotonic();print('prefix',prefix(),flush=True)
    for t in range(35):fine(t)
    print('fine 35/35: every moment 16800..37799, elapsed',round(monotonic()-start,2),flush=True)
    n,m=6048,8064;w=432*gcd(n,m);folded=[]
    for k,target in [(n,52312),(m,69890)]:
        x=survivors(k);assert x.bit_count()==target;f=fold(x,w);folded.append(f)
        print('slope',H*k,'cells missing',target,'projection',f.bit_count(),'elapsed',round(monotonic()-start,2),flush=True)
    overlap=(folded[0]&folded[1]).bit_count();assert overlap==0
    print('common cell period',432*lcm(n,m),'integer period',H*432*lcm(n,m),'overlap',overlap,'PASS all n >= 2397')
if __name__=='__main__':main()
