"""Pinned k=25 moving row + consecutive-three-row lock + centered join.
Run python -B a392684_worker_uniform_lock25.py [--literal]. No search of layouts,
clique, files, or marker primes. Any n above the known finite prefix is covered.
"""
from math import factorial,gcd,lcm,prod,comb
from functools import lru_cache
import sys

K=25; H=12; SH=1
AMIN=117980836499; A=172440575999; CAP=4457980800
U=14*A; DIAM=2*U; G=4194304
PS=(2,3,5,7,11,13,17,19,23)
QS=(32,177147,1953125,5764801,1771561,4826809,1419857,2476099,6436343)
LOW=((75,512),(64,663),(56,495),(81,800),(36,275)); TOP=(7,13); GAP=22
# Left coordinates of five adjacent low pairs, adjacent fine pair, and two long pairs.
LEFT=((4,19,6,8,17,21,2,1),(3,19,6,8,17,21,2,1),(2,4,6,9,17,19,0,1),(2,4,6,8,17,20,0,1))
ROUTES=tuple(tuple((i,i+d) for i,d in zip(rt,(1,)*6+(GAP,)*2)) for rt in LEFT)
USED=tuple(frozenset(i for pair in rt for i in pair) for rt in ROUTES)
C=tuple(factorial(i)*factorial(K-1-i) for i in range(K))

def require(b,msg):
    if not b:raise AssertionError(msg)

def primary(x,p):
    require(x>0,'positive valuation input');q=1
    while x%p==0:q*=p;x//=p
    return q

CHARGES=tuple(primary(factorial(K-1),p)*(q//p) for p,q in zip(PS,QS))

def place(delta):
    for e in (0,-1,1):
        for idx,used in enumerate(USED):
            if delta is None or H+delta-e not in used:return e,idx
    raise AssertionError(('uncovered binary site',delta))

@lru_cache(None)
def reps(F,b,q):
    r=[0]*b
    for d in range(1,q+1):
        if F%d==0 and not r[d%b]:r[d%b]=d
    require(all(r),'incomplete low digit');return r

def audit_moving():
    require(tuple(x for x in range(2,K) if all(x%p for p in range(2,x)))==PS,'all primes, no skip')
    require(len(PS)==len(QS) and all(q>=p and primary(q,p)==q for p,q in zip(PS,QS)) and QS[0]>2*(H+SH),'prime powers')
    require(sum(CHARGES)<=CAP,'budget'); spans=[]
    for rt,used in zip(ROUTES,USED):
        require(len(used)==2*len(rt)==16 and min(used)>=0 and max(used)<K and K-len(used)==len(PS),'disjointness and owner count')
        D=1;lowmass=0
        for (i,j),(b,q) in zip(rt,LOW):
            F=gcd(C[i],C[j]);require(j==i+1 and F%D==0,'low slot');reps(F//D,b,q);lowmass+=2*D*q;D*=b
        R=D;fi,fj=rt[len(LOW)];require(fj==fi+1 and gcd(C[fi],C[fj])%(R*lcm(*range(1,GAP+1)))==0,'fine pair')
        neg=R*((fi-H)*GAP+fj-H);pos=R*(fi-H+(fj-H)*GAP);P=1;B=GAP+1
        for b,(i,j) in zip(TOP,rt[-2:]):
            require(j-i==GAP and gcd(C[i],C[j])%(D*lcm(*range(1,2*b)))==0,'top pair');neg+=D*((i-H)*b+j-H);pos+=D*(i-H+(j-H)*b);B+=P*(b+1);P*=b;D*=b
        M=K+lowmass+CAP;need=R*B+M;require(need<=AMIN<=A<R*(B+P),'slope band')
        ir=max(i for i,j in rt[-2:]);jl=min(j for i,j in rt[-2:]);margins=[]
        for aa in (AMIN,A):
            margins.extend((-(2*SH+1)*aa-2*(neg+(ir-H)*(aa-R*B)+(2*H-ir)*M),2*(pos+(jl-H)*(aa-R*B)-jl*M)-(2*SH+1)*aa))
        require(min(margins)>=0,'offset inequalities');spans.append(min(margins))
    for delta in (None,*range(-H-SH,H+SH+1)):place(delta)
    return spans

def audit_lock():
    # Entire j family in [G,2G], windows j,j+1,j+2. All candidates are
    # y=g*v in [n-U,n+U]; each common f divides the chosen y at every row.
    L=(A*G-AMIN*(G+2))//((2*G)*(G+2));F=-(-AMIN//(2*G));b=sum(1+DIAM//(G*q) for q in QS[1:]);upper=DIAM**(3*b*b);lower=(F*comb(F+L-1,L-1))**2
    require(L>0 and lower>upper,'nonzero-difference product');require(G*(G+1)>DIAM,'two-row overlap');return L,F,b,lower.bit_length()-upper.bit_length()

def example(n,a):
    require(AMIN<=a<=A,'slope');mid=(2*n+a)//(2*a);span=H+SH;delta=(span-mid)%QS[0]-span
    if delta>span:delta=None
    e,idx=place(delta);rt=ROUTES[idx];used=USED[idx];t=mid+e-H;require(t>0,'start');terms=range(t,t+K);spares=[i for i in range(K) if i not in used];co=[int(i in spares) for i in range(K)];deep=(None if delta is None else H+delta-e)
    for z,(p,Q,cap) in enumerate(zip(PS,QS,CHARGES)):
        if z==0 and deep is not None and 0<=deep<K:
            i=deep;spares.remove(i);co[i]=primary(C[i],p)
        else:
            if any(x%Q==0 for x in terms):return None
            i=spares.pop();co[i]=prod(primary(x,p) for x in terms)//primary(t+i,p)
        require(co[i]<=cap,'charge')
    sx=a-sum(co);goal=n-a*t;mx=goal-sum(i*x for i,x in enumerate(co));D=1
    for (i,j),(b,q) in zip(rt,LOW):
        rr=reps(gcd(C[i],C[j])//D,b,q);y=rr[(mx-i*sx)%b];x=rr[(sx-y)%b];co[i]=D*x;co[j]=D*y;sx,s=divmod(sx-x-y,b);mx,v=divmod(mx-i*x-j*y,b);require(s==v==0,'low digits');D*=b
    R=D;fi,fj=rt[-3];co[fi]=R*GAP;co[fj]=R;B=GAP+1;P=1
    for b in TOP:B+=P*(b+1);P*=b
    tune=sx-B;require(0<=tune<P,'top slope');q=tune;extra=[]
    for (i,j),b in zip(rt[-2:],TOP):q,y=divmod(q,b);co[i]=D*(b+y);co[j]=D;extra.append(D*y);D*=b
    r,rem=divmod(goal-sum(i*x for i,x in enumerate(co)),R);require(q==rem==0,'top quotient')
    if r>=GAP*P:
        for (i,j),w in zip(rt[-2:],extra):co[i]-=w;co[j]+=w
        r-=GAP*tune
    require(0<=r<GAP*P,'offset coverage');r,w=divmod(r,GAP);co[fi]-=R*w;co[fj]+=R*w;D=R
    for (i,j),b in zip(rt[-2:],TOP):r,w=divmod(r,b);co[i]-=D*w;co[j]+=D*w;D*=b
    xs=[d*(t+i) for i,d in enumerate(co)];require(r==0 and len(xs)==K and min(xs)>0 and sum(xs)==n and lcm(*xs)==prod(terms),'literal moving witness');return t,xs

def audit_all(literal=False):
    from a392684_worker_uniform_center import bank,candidate,witness
    from a392684_worker_uniform_lift import ranges
    margins=audit_moving();mass=audit_lock();rad=18*A;bi=bank(K,rad,2310,1);row=candidate(K,rad,2310,bi,384,-257,());require(row is not None and row['Gamma']==1953125<=G and rad>=U,'same-A centered rescue')
    low,edge,_=ranges(K);require(low<=2**K-2 and edge>=max((H+SH+2)*A,U+1),'positive-start junction')
    samples=0
    if literal:
        for a in (AMIN,(AMIN+A)//2,A):
            for residue in range(QS[0]):
                for off in (-(a//2),0,(a-1)//2):
                    for z in range(30):
                        mid=32*(1000001+z)+residue;rr=example(a*mid+off,a)
                        if rr is not None:break
                    require(rr is not None,'missing illustration');samples+=1
        N=prod(row['period'].values())
        for c in (-U,0,U):witness(row,N,c);samples+=1
    print('PASS k=25: band',AMIN,A,'charge',sum(CHARGES),'/',CAP,'moving endpoint margins',margins,'lock (L,F,b,bit margin)',mass,'G',G,'center',row['Gamma'],'prefix',low,edge,'literal checks',samples,flush=True)

if __name__=='__main__':audit_all('--literal' in sys.argv)
