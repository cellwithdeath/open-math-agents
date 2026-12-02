"""Reverse-build legal mixed radix banks: each lower digit has a larger
available divisor budget. Return only exact residue-complete tables."""
from math import factorial,gcd,lcm,prod,isqrt
from functools import lru_cache
from bisect import bisect_right
from a392684_stratified import sieve,ceilq,linear_clique
from a392684_residue_digits import rescue_flex
from a392684_medium import prime_table
from a392684_star import Pack

def facs(x,ps):
    z=[]
    for p in ps:
        e=0
        while x%p==0:x//=p;e+=1
        if e:z.append((p,e))
    assert x==1;return z

def divs(x,ps,cap):
    arr=[1]
    for p,e in facs(x,ps):
        orig=arr;arr=orig[:];v=1
        for _ in range(e):
            v*=p
            if v>cap:break
            arr.extend([a*v for a in orig if a*v<=cap])
    arr.sort();return arr

def complete(ds,b,cap):
    hit=bytearray(b);n=0
    for x in ds:
        if x>cap:break
        r=x%b
        if not hit[r]:hit[r]=1;n+=1
        if n==b:return x
    return 0

@lru_cache(48)
def build(l,u,limit=8192,nt=3):
    ps=sieve(u-1);h=l//2;hb=u//2;pc=len(ps);n=h-pc-2*nt-1;d=(h-pc-(hb-h)-1)//2
    if n<=0 or d<=0 or h-pc<nt:return None
    C=gcd(*(factorial(i)*factorial(l-1-i) for i in range(l)));J=lcm(*range(1,h+1));assert C%J==0
    left=C//J;top=[]
    for x in range((h+1)//2,1,-1):
        while len(top)<nt and left%x==0:top.append(x);left//=x
    if len(top)<nt:return None
    top.sort();P=prod(top);tail=P*J;reverse=[];lim0=limit;st=32
    for z in range(n):
        if left==1:break
        cand=divs(left,ps,limit);ds=divs(tail,ps,limit*st)
        # Probe descending candidates sparsely, then exact predicates on each
        # returned digit table. Skipped bases are an efficiency choice only.
        found=False;i=len(cand)-1
        while i>=1:
            b=cand[i];q=complete(ds,b,b*st)
            if q:
                reverse.append((b,q,tail));tail*=b;left//=b;found=True;break
            i=bisect_right(cand,b*15//16)-1
        if not found:break
    if not reverse:return None
    bs=reverse[::-1];R=1;U=0
    for b,q,Jb in bs:
        assert C%(R*Jb)==0;U+=2*R*q;R*=b
    W=P*R;v=1;B=h+1
    for x in top:B+=v*(x+1);v*=x
    cap=W//128;amin=R*B+u+U+cap
    for den in (4,5,6,8,12,16,24,32,48,64):
        A=R*B+W//den
        if 2*(d*W-hb*(A-W))>A:break
    if not (2*(d*W-hb*(A-W))>A and A>amin and cap//u>1):return None
    return bs,top,R,W,U,amin,A,cap//u,J,d

def row(l,u,Z,limit=8192,nt=3):
    o=build(l,u,limit,nt)
    if not o:return None
    _,_,R,W,U,amin,A,T,J,d=o;H=1<<Z;G=ceilq((u//2+1)*A,H);X=isqrt((A-amin)//(2*G))
    if not 16<=X<=2**22 or not rescue_flex(l,u,A,H,X):return None
    B=Pack(l,T,2*H,u).count(2*H);tab=prime_table(1<<X.bit_length())
    for D in (4,3,6,2,8,12,16):
        Y=X//D;s=bisect_right(tab,X)-bisect_right(tab,Y);L=0
        while (Y+1)**(L+1)<=2*H:L+=1
        if s>=2 and linear_clique(s,B,L) and (Y+1)**min(s,256)>128*H*u*u:return [l,u,Z,limit,nt,B,X,Y,s,L]
    return None
if __name__=='__main__':
 import sys
 for k in map(int,sys.argv[1:]):
    o=build(k,k);print('bank',k,o[3].bit_length()/k if o else None,flush=True)
    if o:
        for z in (40,44,36,48,32,50):
            res=row(k,k,z)
            if res:break
        print('cert',k,res,flush=True)
