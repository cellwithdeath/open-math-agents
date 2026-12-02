"""Reconstruct literal witnesses from the modular-pair moving bank. Direct
checks of sum and full lcm (as opposed to reusing the incidence certificate).
"""
from a392684_residue_digits import check_bank,sieve
from math import factorial,lcm,prod
from functools import lru_cache
@lru_cache(2048)
def reps(J,b,L):
    g=[0]*b
    for x in range(1,L+1):
        if J%x==0 and not g[x%b]:g[x%b]=x
    assert all(g);return g

def witness(lo,hi,k,n,a):
    bs,top,R,W,U,amin,A,T,J,d=check_bank(lo,hi);assert amin<=a<=A
    h=k//2;hh=lo//2;t=(2*n+a)//(2*a)-h;assert t>0
    def vp(x,p):
        i=0
        while x%p==0:x//=p;i+=1
        return i
    C=[factorial(i)*factorial(k-1-i) for i in range(k)];co=[1]*k;reserved=set()
    for p in sieve(k-1):
        own=max(range(k),key=lambda i:vp(t+i,p));co[own]*=p**vp(C[own],p);reserved.add(own)
    if sum(x-1 for x in co)>W//128:return None
    pairs=[(i,i+hh) for i in range(hh) if i not in reserved and i+hh not in reserved]
    peak=next(z for z in pairs if z[0]<=h-d and z[1]>=h+d);pairs.remove(peak);toploc=pairs[:len(top)-1]+[peak];assert len(toploc)==len(top)
    used=reserved|{v for z in toploc for v in z};adj=[(i,i+1) for i in range(0,k-1,2) if i not in used and i+1 not in used];fine,*low=adj[:len(bs)+1];assert len(low)==len(bs)
    for i,j in [*toploc,*low,fine]:co[i]=co[j]=0
    sx=a-sum(co);mx=n-a*t-sum(i*c for i,c in enumerate(co));P=1
    for (i,j),(b,lim) in zip(low,bs):
        g=reps(J,b,lim);y=g[(mx-i*sx)%b];x=g[(sx-y)%b]
        co[i]=P*x;co[j]=P*y;P*=b;sx,rr=divmod(sx-x-y,b);mx,qq=divmod(mx-i*x-j*y,b);assert rr==qq==0
    assert P==R;bn=hh+1;v=1
    for b in top:bn+=v*(b+1);v*=b
    digits=sx-bn;assert 0<=digits<v;v=1;dy=[];i,j=fine;co[i]=R*hh;co[j]=R
    for (i,j),b in zip(toploc,top):
        digits,y=divmod(digits,b);dy.append(y);co[i]=R*v*(b+y);co[j]=R*v;v*=b
    assert digits==0;s=n-a*t-sum(i*c for i,c in enumerate(co));q,r=divmod(s,R);assert r==0 and 0<=q<hh*v
    dig,z=divmod(q,hh);i,j=fine;co[i]-=R*z;co[j]+=R*z;v=1
    for (i,j),b in zip(toploc,top):
        dig,z=divmod(dig,b);co[i]-=R*v*z;co[j]+=R*v*z;v*=b
    xs=[c*(t+i) for i,c in enumerate(co)]
    assert dig==0 and len(xs)==k and min(xs)>0 and sum(co)==a and all(ci%c==0 for ci,c in zip(C,co)) and sum(xs)==n and lcm(*xs)==prod(range(t,t+k));return t
if __name__=='__main__':
    cases=0
    for lo,hi,k in [(384,399,384),(384,399,399),(512,525,512),(512,525,525),(946,959,959)]:
        o=check_bank(lo,hi);assert o;low,high=o[5:7]
        for a in (low,(low+high)//2,high):
            for delta in (-(a//2),0,(a-1)//2):
                for trial in range(1,500):
                    n=a*(trial+10000+k//2)+delta
                    if witness(lo,hi,k,n,a) is not None:break
                else:raise AssertionError('no literal witness');
                cases+=1
    print('PASS',cases,'literal witnesses incl. both endpoints of slope and offset bands')
