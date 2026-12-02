"""Use non-small prime owners as multiplicative units on EARLY adjacent
low pairs. Later clean pairs cost no owner factors. Sort early edges by load;
products of all their corrections use disjoint assigned prime powers.
"""
from a392684_unit_bank import *
from a392684_stratified import iroot

@lru_cache(64)
def bank(l,u,limit=65536,nt=3,tail=5,pcut=8):
    orig=improved(l,u,limit,nt,tail)
    if not orig:return None
    clean,top,R0,W0,U0,_,A0,_,J,d,_=orig
    h=l//2;hb=u//2;threshold=max(5,l//pcut);ps=sieve(u-1);sps=[p for p in ps if p<=threshold];p=len(ps);n=h-len(sps)-2*nt-1-len(clean)
    if n<=0:return None
    C=gcd(*(factorial(i)*factorial(l-1-i) for i in range(l)));left=C//(J*W0);smallbudget=1;J0=1
    for q,e in facs(left,sieve(l-1)):
        if q<=threshold:smallbudget*=q**e
    for q,e in facs(J,sieve(l-1)):
        if q<=threshold:J0*=q**e
    LM=1
    for q in ps:
        if q<=threshold:continue
        v=u-1
        while v:v//=q;LM*=q**v
    early=[]
    if smallbudget%2==0 and n>=2:early=[(2,2,False)];smallbudget//=2
    while len(early)<n and smallbudget>1:
        choices=divs(smallbudget,sps,limit);i=len(choices)-1
        while i>=1:
            b=choices[i];v=unitcap(J0,b,l)
            if v:early.append((b,b*v,True));smallbudget//=b;break
            i=bisect_right(choices,15*b//16)-1
        else:break
    if not early:return None
    early=early[:1]+sorted(early[1:],key=lambda x:-ceilq(x[1],x[0]));re=prod(b for b,_,_ in early);W=re*W0;R=re*R0;assert C%(J*W)==0
    H0=h+1;v=1
    for c in top:H0+=v*(c+1);v*=c
    for den in (3,4,5,6,8,12,16,24,32,48,64):
        A=R*H0+W//den
        if 2*(d*W-hb*(A-W))>A:break
    if 2*(d*W-hb*(A-W))<=A:return None
    # For each edge max(s_left,s_right)<=T when all canonical b_i<=T.
    # The j-th largest edge correction is also <=floor(LM^(1/j)).
    ub=[iroot(LM,j) for j in range(1,len(early)+1)]
    def minA(T):
        xx=1;cost=0
        for (b,q,_),cap in zip(early,ub):cost+=2*xx*q*min(T,cap);xx*=b
        return R*H0+u*T+cost+re*U0
    # Keep at least half the outer slope slack, optimize threshold over it.
    amin=R*H0+(A-R*H0)//2;lk=0;uk=W
    while lk+1<uk:
        z=(lk+uk)//2
        if minA(z)<=amin:lk=z
        else:uk=z
    if lk<=1:return None
    return early,clean,top,threshold,R,W,amin,A,lk,J,J0,d

def row(l,u,z,limit=65536,nt=3,tail=5,pcut=8):
    o=bank(l,u,limit,nt,tail,pcut)
    if not o:return None
    _,_,_,_,R,W,amin,A,T,J,J0,d=o;H=1<<z;G=ceilq((u//2+1)*A,H);X=isqrt((A-amin)//(2*G))
    if not 16<=X<=2**22 or not rescue_flex(l,u,A,H,X):return None
    B=Pack(l,T,H*2,u).count(2*H);tab=prime_table(1<<X.bit_length());
    for div in (4,3,6,2,8,12,16):
        Y=X//div;s=bisect_right(tab,X)-bisect_right(tab,Y);L=0
        while (Y+1)**(L+1)<=2*H:L+=1
        if s>=2 and linear_clique(s,B,L) and (Y+1)**min(s,256)>128*H*u*u:return [l,u,z,limit,nt,tail,pcut,B,X,Y,s,L]
    return None
if __name__=='__main__':
 import sys
 for k in map(int,sys.argv[1:]):
    o=bank(k,k);print('improved',k,(len(o[0]),o[5].bit_length()/k,o[8].bit_length()/k) if o else None,flush=True)
    if o:
        hit=None
        for z in (36,40,44,32,48,30,50):
            hit=row(k,k,z)
            if hit:break
        print('cert',k,hit,flush=True)
