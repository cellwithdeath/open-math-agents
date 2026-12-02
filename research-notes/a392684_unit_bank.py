"""Amplify early modular radices by recycling the current radix's own budget.
To realize any residue mod b it suffices to cover UNITS by divisors of J:
g=gcd(r,b), lift r/g mod b/g to a unit mod b, and take g times its representative.
This is a divisor of bJ, not necessarily of J; the current radix is unspent.
All acceptances below use exact integers, including the upper coefficient cost.
"""
from a392684_residue_digits import build,check_bank,rescue_flex
from a392684_reverse_bank import divs,facs
from a392684_star import sieve,ceilq,lcm,prod,gcd,factorial,isqrt,Pack
from a392684_stratified import linear_clique
from a392684_medium import prime_table
from functools import lru_cache
from bisect import bisect_right

@lru_cache(32)
def small(J,l):return divs(J,sieve(l-1),1<<21)

@lru_cache(8192)
def unitcap(J,b,l):
    ps=sieve(l-1);phi=b;pr=facs(b,ps)
    for p,_ in pr:phi=phi//p*(p-1)
    seen=bytearray(b);n=0
    for v in small(J,l):
        r=v%b
        if not seen[r] and gcd(r,b)==1:
            seen[r]=1;n+=1
            if n==phi:return v
    # Modular multiplication permutes units. Bounding ALL new representatives
    # by the product of used prime powers avoids enumerating huge divisors.
    if b>131072:return 0
    have={1};bound=1
    for p,e in facs(J,ps):
        if b%p==0:continue
        old=have;have=set(old);mult=1
        for j in range(e):
            mult=mult*p%b;have.update(x*mult%b for x in old)
            if len(have)==phi:return bound*p**(j+1)
        bound*=p**e
    return 0

@lru_cache(64)
def improved(l,u,limit=65536,nt=3,tail=5):
    h=l//2;hb=u//2;ps=sieve(l-1);pc=len(sieve(u-1));d=(h-pc-(hb-h)-1)//2;nr=h-pc-2*nt-1
    if d<=0 or nr<=tail:return None
    C=gcd(*(factorial(i)*factorial(l-1-i) for i in range(l)));J=lcm(*range(1,h+1));left=C//J;top=[]
    for x in range((h+1)//2,1,-1):
        while len(top)<nt and left%x==0:top.append(x);left//=x
    if len(top)!=nt:return None
    top.sort();P=prod(top);B=h+1;v=1
    for x in top:B+=v*(x+1);v*=x
    # The cheap final low digits keep the costly early representatives harmless.
    from a392684_residue_digits import digit_cap
    suffix=[]
    for x in reversed(divs(left,ps,min(limit,8192))):
        if x<=1 or J%x or left%x or len(suffix)==tail:continue
        q=digit_cap(J,x,8192,48)
        if q:
            while left%x==0 and len(suffix)<tail:suffix.append((x,q,False));left//=x
    early=[]
    rsuf=prod(b for b,q,_ in suffix);survivable=rsuf*P//(64*nr)
    for turn in range(nr-len(suffix)):
        if left==1:break
        choices=divs(left,ps,limit);idx=len(choices)-1;found=False
        while idx>=1:
            b=choices[idx];q=unitcap(J,b,l)
            if q and q<survivable*prod(x for x,y,z in early):
                early.append((b,b*q,True));left//=b;found=True;break
            idx=bisect_right(choices,15*b//16)-1
        if not found:break
    bs=sorted(early+suffix,key=lambda z:-ceilq(z[1],z[0]));R=1;U=0
    for b,q,_ in bs:U+=2*R*q;R*=b
    W=R*P;assert C%(J*W)==0 and all(J%i==0 for i in range(1,2*top[-1]))
    for den in (3,4,5,6,8,12,16,24,32,48,64):
        A=R*B+W//den
        if 2*(d*W-hb*(A-W))>A:break
    for own in (32,64,128):
        cap=W//own;amin=R*B+u+U+cap
        if amin<A and cap//u>1 and 2*(d*W-hb*(A-W))>A:return bs,top,R,W,U,amin,A,cap//u,J,d,own
    return None

def row(l,u,z,limit=65536,nt=3,tail=5):
    o=improved(l,u,limit,nt,tail)
    if not o:return None
    bs,top,R,W,U,amin,A,T,J,d,own=o;H=1<<z;G=ceilq((u//2+1)*A,H);X=isqrt((A-amin)//(2*G))
    if not 16<=X<=2**22 or not rescue_flex(l,u,A,H,X):return None
    B=Pack(l,T,H*2,u).count(H*2);tab=prime_table(1<<X.bit_length());
    for div in (4,3,6,2,8,12,16):
        Y=X//div;s=bisect_right(tab,X)-bisect_right(tab,Y);L=0
        while (Y+1)**(L+1)<=2*H:L+=1
        if s>=2 and linear_clique(s,B,L) and (Y+1)**min(s,256)>128*H*u*u:return [l,u,z,limit,nt,tail,B,X,Y,s,L]
    return None
def cover(lo,hi):
    rows=[]
    def visit(l,u):
        if u-l>=8:
            m=(l+u)//2;return visit(l,m) and visit(m+1,u)
        for n,t,lim in [(3,5,65536),(3,9,65536),(4,7,65536),(3,7,131072)]:
            for z in (40,44,36,48,38,42,46,50,52):
                hit=row(l,u,z,lim,n,t)
                if hit:rows.append(hit);print('bin',*hit,flush=True);return True
        if l==u:print('uncertified',l,flush=True);return False
        m=(l+u)//2;return visit(l,m) and visit(m+1,u)
    assert visit(lo,hi);n=lo
    for a,b,*_ in rows:assert a==n;n=b+1
    assert n==hi+1;return rows

if __name__=='__main__':
 import sys
 if sys.argv[1]=='cover':
    import json
    rows=cover(int(sys.argv[2]),int(sys.argv[3]));print('PASS',len(rows),'bins',flush=True)
    if len(sys.argv)>4:
        with open(sys.argv[4],'x',encoding='utf8') as f:json.dump(rows,f,separators=(',',':'))
    sys.exit()
 for k in map(int,sys.argv[1:]):
    o=improved(k,k);print('bank',k,((o[3].bit_length()/k),len(o[0])) if o else None,flush=True)
    hit=None
    if o:
      for z in (40,44,48,36,50,52,54):
        hit=row(k,k,z)
        if hit:break
    print('cert',k,hit,flush=True)
