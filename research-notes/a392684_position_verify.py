"""Exact standalone layout checker and original-definition examples for orders 33..39.
Run with Python >=3.10; the common prime-clique and centered rescue helpers are reused."""
from math import factorial,lcm,gcd,isqrt,prod
from bisect import bisect_right
from a392684_position_rows import ROWS
from a392684_position_routes import ROUTES
from a392684_unit_witness import reps
from a392684_stratified import sieve,ceilq,linear_clique
from a392684_worker_uniform_center import bank,candidate,literal
from a392684_worker_uniform_lift import ranges

def primary(x,p):
 q=1
 while x%p==0:x//=p;q*=p
 return q

def setup(row):
 v,scale,z,q,rule=row;k,top,fine,bs,low=v;routes,policy=ROUTES[k];C=[factorial(i)*factorial(k-1-i) for i in range(k)];h=k//2;gap=top[0][1]-top[0][0];d=min(h-top[-1][0],top[-1][1]-h);ps=sieve(k-1);F=factorial(k-1)
 for rt in routes:
    used=[i for e in rt for i in e];assert all(0<=i<k for i in used) and len(used)==len(set(used)) and len(used)+len(ps)<=k and len(rt)==len(low)+1+len(bs);R=1;U=0
    for (_,b,cap),(i,j) in zip(low,rt):
        assert j==i+1 and gcd(C[i],C[j])%R==0;cap*=scale or 1;digits=reps(gcd(C[i],C[j])//R,b,cap);assert all(0<x<=cap for x in digits);U+=2*R*cap;R*=b
    i,j=rt[len(low)];assert j==i+1 and gcd(C[i],C[j])%(R*lcm(*range(1,gap+1)))==0;B=gap+1;P=1
    for b,(i,j) in zip(bs,rt[len(low)+1:]):
        assert j-i==gap and gcd(C[i],C[j])%(R*P*lcm(*range(1,2*b)))==0;B+=P*(b+1);P*=b
    assert min(h-rt[-1][0],rt[-1][1]-h)>=d
 W=R*P;A=min(R*(B+P)-1,(2*(d+h)*W-1)//(2*h+1));slack=A-R*B-U-k;budget=slack//2;amin=R*B+U+k+budget
 if scale:
    T2=budget//2;T=(budget-T2)//(len(ps)-1);assert T2>=primary(F,2)
 else:T=budget//len(ps);T2=T
 assert T>=2 and A>amin and 2*(d*W-h*(A-W))>A
 qs=[]
 for p in ps:
    pw=primary(F,p);Q=p
    while Q*pw<=(T2 if p==2 else T):Q*=p
    qs.append(Q)
 if scale:
    assert qs[0]>2*h and set(policy)==set(range(-h,h+1))
    for delta,(mir,idx) in policy.items():
        assert mir in (0,1) and h+(1-2*mir)*delta not in {i for e in routes[idx] for i in e}
 H=1<<z;G=ceilq((h+1)*A,H);X=isqrt((A-amin)//(2*G));occ=sum(1+2*H//q0 for q0 in qs[int(bool(scale)):]);pr=sieve(X)
 for den in (4,3,6,2,8,12,16):
    Y=X//den;s=len(pr)-bisect_right(pr,Y);L=0
    while (Y+1)**(L+1)<=2*H:L+=1
    if s>=2 and linear_clique(s,occ,L) and (Y+1)**s>2*(h+1)*A:break
 else:raise AssertionError('missing direct lock')
 assert ranges(k)[0]<=2**k-2 and ranges(k)[1]>(h+2)*A;info=bank(k,k*A,q,rule);assert info
 rr=candidate(k,k*A,q,info,8192,-257,());assert rr and rr['Gamma']<=G and rr['H']>=(h+1)*A and prod(rr['period'].values())//rr['B']>(k-1)//2
 return amin,A,T,T2,qs[0],G,rr,C

def decode(row,param,n,a):
 v,scale,*_=row;k,_,_,bs,low=v;routes,policy=ROUTES[k];amin,A,T,T2,Q2,G,rr,C=param;assert amin<=a<=A;h=k//2;center=(2*n+a)//(2*a);mir=idx=0;delta=(h-center)%Q2-h
 if scale and delta<=h:mir,idx=policy[delta]
 rt=routes[idx];c0=k-1-h if mir else h;t=center-c0;assert t>0
 loc=lambda i:k-1-i if mir else i
 free=sorted(set(range(k))-{i for e in rt for i in e});co=[int(i in free) for i in range(k)];ps=sieve(k-1);site=None
 if scale and delta<=h:
    i=h+(1-2*mir)*delta
    if 0<=i<k:site=i;assert i in free;free.remove(i)
 for p in ps:
    i=site if site is not None and p==2 else free.pop();q=prod(primary(t+j,p) for j in range(k));co[i]=q//primary(t+loc(i),p)
    if p==2 and i==site:assert co[i]==primary(C[i],2)
    elif q>(T2 if p==2 else T):return None
 sx=a-sum(co);goal=n-a*t;goal=(k-1)*a-goal if mir else goal;mx=goal-sum(i*x for i,x in enumerate(co));D=1
 for (_,b,cap),(i,j) in zip(low,rt):
    rep=reps(gcd(C[i],C[j])//D,b,cap*(scale or 1));y=rep[(mx-i*sx)%b];x=rep[(sx-y)%b];co[i]=D*x;co[j]=D*y;sx,rem=divmod(sx-x-y,b);mx,rem2=divmod(mx-i*x-j*y,b);assert rem==rem2==0;D*=b
 top=rt[len(low)+1:];gap=top[0][1]-top[0][0];R=D;P=1;B=gap+1
 for b in bs:B+=P*(b+1);P*=b
 y=sx-B;assert 0<=y<P;fi,fj=rt[len(low)];co[fi]=R*gap;co[fj]=R;D=R
 for b,(i,j) in zip(bs,top):y,dig=divmod(y,b);co[i]=D*(b+dig);co[j]=D;D*=b
 q,rem=divmod(goal-sum(i*x for i,x in enumerate(co)),R);assert rem==0 and 0<=q<gap*P;q,z=divmod(q,gap);co[fi]-=R*z;co[fj]+=R*z;D=R
 for b,(i,j) in zip(bs,top):q,z=divmod(q,b);co[i]-=D*z;co[j]+=D*z;D*=b
 xs=[x*(t+loc(i)) for i,x in enumerate(co)];assert q==0 and len(xs)==k and min(xs)>0 and sum(xs)==n and lcm(*xs)==prod(range(t,t+k));return (int(site is not None),mir)

if __name__=='__main__':
 import sys
 assert __debug__ and [q[0][0] for q in ROWS]==list(range(33,40));cnt=0;special=0;rev=0
 for row in ROWS:
    p=setup(row);amin,A,T,T2,Q,G,rr,C=p;k=row[0][0];h=k//2
    if '--literal' in sys.argv:
     for a in (amin,A):
      for sg in (-1,1):
       for delta in (range(-h,h+1) if row[1] else (0,)):
        for j in range(5,90):
            n=a*(j*Q-delta)+sg*((a-1)//2);v=decode(row,p,n,a)
            if v is not None:break
        else:raise AssertionError('no example')
        cnt+=1;special+=v[0];rev+=v[1]
    print(k,'G',G,'required',rr['Gamma'],flush=True)
 print('PASS 33..39;',cnt,'literal examples;',special,'canonical 2 owners;',rev,'reflections')
