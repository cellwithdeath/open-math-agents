"""A392684: verify shifted complete modular banks, separate primary budgets,
clique lock and centered rescue for every total, at order 26; an extra prime is carried by its unique raw multiple."""
from math import prod,gcd,lcm,isqrt,factorial
from itertools import combinations
from a392684_sparefree_row_26 import ROW,SKIP
from a392684_unit_witness import reps
from a392684_stratified import sieve,ceilq,linear_clique
from a392684_worker_uniform_center import bank,candidate,literal
from a392684_worker_uniform_lift import ranges

def primary(x,p):
 v=1
 while x%p==0:x//=p;v*=p
 return v

def placement(k,sh,used,ds,center,avoid):
 h=k//2
 for e in sorted(range(-sh,sh+1),key=abs):
  for sign in (1,-1):
    start=center+e-(h if sign==1 else k-1-h)
    if any((-start)%p<k-p for p in avoid):continue
    blocked={h+sign*(d-e) for d in ds};
    for idx,slots in enumerate(used):
        if slots.isdisjoint(blocked):return e,sign,idx
 raise AssertionError(('uncovered owner geometry',k,ds))

def audit(row):
 v,sh,scale,mode,amin,A,cap,z,Y,qs,center,routes=row;k,_,_,bs,low=v;h=k//2;C=[factorial(i)*factorial(k-1-i) for i in range(k)];ps=sieve(k-1);avoid=ps[-SKIP:];ps=ps[:-SKIP];assert all(k<=2*p for p in avoid)
 F=factorial(k-1);assert 0<=mode<=2 and len(ps)==len(qs) and 0<amin<A
 cost=[]
 for idx,(p,Q) in enumerate(zip(ps,qs)):
    assert Q>=p and primary(Q,p)==Q
    pw=primary(F,p);qcost=pw*(Q//p) if Q>p else 1
    if idx<mode:assert Q>2*(h+sh) and qcost>=pw
    cost.append(qcost)
 assert sum(cost)<=cap
 used=[];gaps=[]
 for rt in routes:
    uu=[x for e in rt for x in e];assert len(uu)==len(set(uu)) and min(uu)>=0 and max(uu)<k and k-len(uu)>=len(ps);used.append(set(uu));assert len(rt)==len(low)+1+len(bs);R=1;U=0
    for (i,j),(_,b,q) in zip(rt,low):
        assert j==i+1 and b>=2 and gcd(C[i],C[j])%R==0;dc=q*scale;rep=reps(gcd(C[i],C[j])//R,b,dc);assert len(rep)==b and all(0<x<=dc and x%b==r for r,x in enumerate(rep));U+=2*R*dc;R*=b
    fi,fj=rt[len(low)];top=rt[len(low)+1:];gap=top[0][1]-top[0][0];gaps.append(gap);assert fj==fi+1 and gap>0 and gcd(C[fi],C[fj])%(R*lcm(*range(1,gap+1)))==0
    B=gap+1;P=1;neg=R*((fi-h)*gap+(fj-h));pos=R*((fi-h)+(fj-h)*gap)
    for b,(i,j) in zip(bs,top):
        assert j-i==gap and b>=2 and gcd(C[i],C[j])%(R*P*lcm(*range(1,2*b)))==0
        neg+=R*P*((i-h)*b+(j-h));pos+=R*P*((i-h)+(j-h)*b);B+=P*(b+1);P*=b
    M=U+k+cap;assert amin>=R*B+M and A<R*(B+P);ir=max(i for i,j in top);jl=min(j for i,j in top)
    # Test both ends of a closed affine inequality in slope, using actual locations.
    for a in (amin,A):
        assert 2*(neg+(ir-h)*(a-R*B)+(2*h-ir)*M)<=-(2*sh+1)*a
        assert 2*(pos+(jl-h)*(a-R*B)-jl*M)>=(2*sh+1)*a
 assert len(set(gaps))==1
 for m in range(mode+1):
    for ds in combinations(range(-h-sh,h+sh+1),m):
        for mid in range(prod(avoid)):placement(k,sh,used,ds,mid,avoid)
 H=1<<z;G=ceilq((h+sh+1)*A,H);X=isqrt((A-amin)//(2*G));assert X>Y>=1;markers=[p for p in sieve(X) if p>Y];L=0
 while (Y+1)**(L+1)<=2*H:L+=1
 qs_count=([qs[0]*qs[1]] if mode==2 else [])+list(qs[mode:]);count=sum(1+2*H//q for q in qs_count);assert linear_clique(len(markers),count,L) and prod(markers)>2*(h+sh+1)*A
 low0,edge,_=ranges(k);assert low0<=2**k-2 and edge>(h+sh+2)*A
 rad,K,q,rule,bq,gam=center;assert rad>=(h+sh+1)*A and bq<0
 info=bank(k,rad,q,rule);assert info;rr=candidate(k,rad,q,info,K,bq,());assert rr and rr['Gamma']==gam<=G and prod(rr['period'].values())//rr['B']>(k-1)//2
 return rr,G,C,cost,used

def moving(row,ctx,n,a):
 v,sh,scale,mode,amin,A,cap,z,Y,qs,center,routes=row;k,_,_,bs,low=v;rr,G,C,cost,used=ctx;h=k//2;ps=sieve(k-1);avoid=ps[-SKIP:];ps=ps[:-SKIP];cen=(2*n+a)//(2*a);span=h+sh;ds={}
 for p,Q in zip(ps[:mode],qs[:mode]):
    d=(span-cen)%Q-span
    if d<=span:ds[p]=d
 if len(set(ds.values()))<len(ds):return
 e,sign,idx=placement(k,sh,used,set(ds.values()),cen,avoid);rt=routes[idx];loc=lambda i:i if sign==1 else k-1-i;t=cen+e-loc(h);assert t>0
 co=[int(i not in used[idx]) for i in range(k)];sites={p:h+sign*(delta-e) for p,delta in ds.items() if 0<=h+sign*(delta-e)<k};spare=[i for i in range(k) if co[i] and i not in sites.values()]
 for j,(p,Q,Tp) in enumerate(zip(ps,qs,cost)):
    if p in sites:i=sites[p];co[i]=primary(C[i],p)
    else:
        if any((t+m)%Q==0 for m in range(k)):return
        i=spare.pop();co[i]=prod(primary(t+m,p) for m in range(k))//primary(t+loc(i),p)
    assert co[i]<=Tp
 sx=a-sum(co);goal=n-a*t;goal=(k-1)*a-goal if sign==-1 else goal;mx=goal-sum(i*x for i,x in enumerate(co));D=1
 for (i,j),(_,b,q) in zip(rt,low):
    rep=reps(gcd(C[i],C[j])//D,b,q*scale);y=rep[(mx-i*sx)%b];x=rep[(sx-y)%b];co[i]=D*x;co[j]=D*y;D*=b;sx,r=divmod(sx-x-y,b);mx,s=divmod(mx-i*x-j*y,b);assert r==s==0
 R=D;fi,fj=rt[len(low)];top=rt[len(low)+1:];gap=top[0][1]-top[0][0];P=1;B=gap+1
 for b in bs:B+=P*(b+1);P*=b
 tuning=sx-B;assert 0<=tuning<P;q=tuning;co[fi]=R*gap;co[fj]=R;digs=[]
 for b,(i,j) in zip(bs,top):q,y=divmod(q,b);co[i]=D*(b+y);co[j]=D;digs.append(D*y);D*=b
 q,r=divmod(goal-sum(i*x for i,x in enumerate(co)),R);assert r==0;right=False
 if q>=gap*P:
    for (i,j),w in zip(top,digs):co[i]-=w;co[j]+=w
    q-=gap*tuning;right=True
 assert 0<=q<gap*P;q,w=divmod(q,gap);co[fi]-=R*w;co[fj]+=R*w;D=R
 for (i,j),b in zip(top,bs):q,w=divmod(q,b);co[i]-=D*w;co[j]+=D*w;D*=b
 xs=[x*(t+loc(i)) for i,x in enumerate(co)];assert q==0 and min(xs)>0 and len(xs)==k and sum(xs)==n and lcm(*xs)==prod(range(t,t+k));return e,sign,right,len(sites)

def samples(row,ctx):
 v,sh,scale,mode,amin,A,cap,z,Y,qs,center,rt=row;k=v[0];h=k//2;span=h+sh;tot=[0]*5
 for a in (amin,A):
  for off in (-(a//2), (a-1)//2):
   for m in range(mode+1):
    for ds in combinations(range(-span,span+1),m):
        # CRT provides trial centers deliberately exercising each distinct special-site placement.
        u=0;per=1
        for d,Q in zip(ds,qs):u+=per*(((-d-u)*pow(per,-1,Q))%Q);per*=Q
        for jj in range(40):
            mid=(1111+jj)*per+u;n=a*mid+off;v0=moving(row,ctx,n,a)
            if v0 is not None:break
        else:raise AssertionError(('no example',k,m,ds))
        e,sg,r,s=v0;tot=[u+w for u,w in zip(tot,(1,e!=0,sg<0,r,s>0))]
 return tot
if __name__=='__main__':
 import sys
 assert __debug__ and ROW[0][0]==26 and SKIP==1
 ctx=audit(ROW);print('PASS original order 26, lock',ctx[1],'rescue',ctx[0]['Gamma'],'examples',samples(ROW,ctx) if '--literal' in sys.argv else '-')
