"""Exact interval proof for bounded orders. One bank and one packing majorant
per interval. Output a row only after checking *both* locking and centered rescue.
"""
from a392684_star import Pack,sieve,ceilq,prod,lcm,gcd,factorial,isqrt
from a392684_stratified import linear_clique
from functools import lru_cache
from bisect import bisect_right
import sys,json

@lru_cache(None)
def base(lo,hi):
    primes=sieve(hi);pc=len(primes);r=(lo-pc-6)//2;h=lo//2;hb=hi//2
    if r<4:return None
    common=gcd(*(factorial(i)*factorial(lo-1-i) for i in range(lo)))
    bank=None
    for m in range((lo-1)//4+1,1,-1):
        L=lcm(*range(1,2*m));
        if common%L:continue
        budget=common//L;bs=[]
        for x in range(m,1,-1):
            while len(bs)<r and budget%x==0:bs.append(x);budget//=x
        if len(bs)==r and bs[0]==m:bank=sorted(bs);break
    if not bank:return None
    W=prod(bank);D=W//m;amax=hi+3*(hb-1);amin=lo+3*(h-1);v=1
    for x in bank:amax+=v*(x+1)-2;amin+=v*(x+1)-2;v*=x
    d=(r-1-pc)//2
    if d<=0 or h-d-pc<0 or h+d+pc>=lo or h-pc-2<3:return None
    E=W//128
    for den in (2,3,4,6,8,16):
        S=W//den;A=amax+S
        if 2*(d*(W-S)-hb*(6*D+E+4*hi))>A:break
    else:return None
    # If E_total>E some b_i>E/k. The monotone integer lower suffices.
    T=E//hi
    if T<=1:return None
    return W,amin+S,A,E,S,T,den

@lru_cache(None)
def prime_table(x):return sieve(x)

def rescue(lo,hi,Al,Au,H,X):
    # Uniformly over the bin use fixed K, and actual centered C,B separately for
    # every k. Bounding primaries via Legendre directly costs little at this scale.
    Mmax=128*H*hi**2*X;Gamma=ceilq(3*lo*Al,Mmax)
    if 128*H*lo**2<=2 or Mmax>lo*Al or (lo//2+1)*Al<1000*H:return False
    if 2**(4*lo**2-1)//(4*lo**2)<=2*hi*Au:return False
    K=2**(lo//8);bases=[]
    for p in sieve(lo-1):
        x=p
        while x*p<=K:x*=p
        if x<=K:bases.append(x)
    bases.sort(reverse=True);limit=1;Cmax=factorial((hi-1)//2)*factorial(hi//2)
    for idx,x in enumerate(bases,1):
        limit*=x
        if limit>max(Cmax,4*hi*Au):break
    else:return False
    if 3*idx>(lo-1)//2:return False
    Cmin=factorial((lo-1)//2)*factorial(lo//2)
    return (Cmin>80*hi*Au*K+8*hi and hi*Au<factorial(lo) and
            Gamma>=2**(hi+1)*max(hi*hi,K*K))

def check(lo,hi,Z,depthnote=False):
    data=base(lo,hi)
    if not data:return None
    W,Al,A,E,S,T,den=data;H=2**Z;Gmax=ceilq((hi//2+1)*A,H);width=(S-E)//(2*Gmax)
    X=isqrt(width)
    if X<16 or X>2**22:return None
    p=Pack(lo,T,2*H,hi);b=p.count(2*H);tab=prime_table(1<<X.bit_length())
    for div in (4,3,6,2,8,12,16):
        Y=X//div;s=bisect_right(tab,X)-bisect_right(tab,Y);L=0
        while (Y+1)**(L+1)<=2*H:L+=1
        if s>=2 and linear_clique(s,b,L) and (Y+1)**min(s,256)>128*H*hi**2 and rescue(lo,hi,Al,A,H,X):return [lo,hi,Z,den,b,X,Y,s,L]
    return None

def cover(lo,hi):
    found=[]
    def visit(l,u):
        if u-l>=16:
            v=(l+u)//2;return visit(l,v) and visit(v+1,u)
        for Z in (48,44,46,50,42,52,40,54,38,56):
            hit=check(l,u,Z)
            if hit:found.append(hit);return True
        if l==u:print('uncertified',l,flush=True);return False
        v=(l+u)//2;return visit(l,v) and visit(v+1,u)
    assert visit(lo,hi);n=lo
    for l,u,*_ in found:assert l==n;n=u+1
    assert n==hi+1;return found
if __name__=='__main__':
 lo,hi=map(int,sys.argv[1:3]);rows=cover(lo,hi);print('PASS',lo,hi,len(rows),'bins',flush=True)
 if len(sys.argv)>3:
    with open(sys.argv[3],'x',encoding='utf8') as f:json.dump(rows,f,separators=(',',':'))
