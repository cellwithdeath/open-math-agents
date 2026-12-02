"""Scalar check on exact integer targets: reconstruct the twelve actual parts.
No acceptance from a bitset alone. Includes direct recomputation of owner masks
for the entire joint start period, and exact finite prefix endpoints.
"""
from math import lcm,prod,factorial
from itertools import product
from a392684_three_free import Three,slots

def reconstruct(p,A,cap,policy,n):
    Q=p.Q;C=p.C;e=p.e
    for sign in (1,-1):
      u,r=divmod(sign*n,A)
      for j in (5,6,4,7,3,8,2,9,1,10,0):
        t=u-j;B=A*j+r;T=(t%p.M)+p.M;P=prod(range(T,T+12));full={q:[i for i,c in enumerate(C) if P//((T+i)*c)%q] for q in (2,3,5)}
        allowed5=[None] if any(i in p.outer for i in full[5]) else full[5]
        for i2,i3,i5 in product(full[2],full[3],allowed5):
          if policy=='diag' and i2!=i3:continue
          ds=[[d for d in opts if d<=A and (i!=i2 or c//d%2) and (i!=i3 or c//d%3) and (i!=i5 or c//d%5) and (i!=e or (d<=cap and ((T+e)%7 or c//d%7)))] for i,(opts,c) in enumerate(zip(p.opt,C))];
          if not all(ds) or sum(map(min,ds))>A:continue
          lim=A//Q;dp=[[1]+[0]*lim]
          for h in p.outer:
            nxt=[0]*(lim+1);pre=dp[-1];dsq=[d//Q for d in ds[h]]
            for x,b in enumerate(pre):
                if not b:continue
                for d in dsq:
                    if x+d>lim:break
                    nxt[x+d]|=b<<(h*d)
            dp.append(nxt)
          # Given x=d_e, the two remainders determine y=d_5,z=d_6 mod Q.
          for x in ds[e]:
           zz=(B-5*A+(5-e)*x)%Q
           for z in ds[6]:
            if z%Q!=zz:continue
            for y in ds[5]:
             s,rr=divmod(A-x-y-z,Q);b,v=divmod(B-e*x-5*y-6*z,Q)
             if rr or v or min(b,s)<0 or not (dp[-1][s]>>b)&1:continue
             co={e:x,5:y,6:z}
             for ix in reversed(range(len(p.outer))):
                h=p.outer[ix]
                for d in ds[h]:
                    v=d//Q
                    if s>=v and b>=h*v and (dp[ix][s-v]>>(b-h*v))&1:break
                else:raise AssertionError('no predecessor')
                co[h]=d;s-=v;b-=h*v
             assert s==b==0
             if sign<0:t=-t-11;co={i:co[11-i] for i in range(12)}
             xs=[co[i]*(t+i) for i in range(12)]
             assert t>0 and min(xs)>0 and sum(xs)==n and lcm(*xs)==prod(range(t,t+12));return t,xs
    return None

if __name__=='__main__':
    p=Three(0);C=p.C
    for T in range(1,p.M+1):
        P=prod(range(T,T+12))
        for q,mod,tab in zip((2,3,5),p.mods,p.tabs):
            assert tab[T%mod]==sum(1<<i for i,c in enumerate(C) if P//((T+i)*c)%q)
    z=[1024,243,25,7,11];assert lcm(*z)==factorial(12);lo=sum(z)+7;hi=sum(z)+factorial(12)//factorial(5)-1
    assert (lo,hi)==(1317,3992989) and hi>=11*136986-66
    print('PASS 226800 direct owner masks; prefix',lo,hi,flush=True)
    period=20712283200;N=10**12*period
    for e,f,cap,policy,rr in [(0,6,1200,'diag',6),(1,4,10000,'diag',0),(0,1,1200,'all',654321),(0,2,1200,'all',654321),(0,6,1200,'diag',-6)]:
        hit=reconstruct(Three(e),22831*f,cap,policy,N+rr);print('literal residue',rr,'slope',22831*f,'witness',bool(hit),flush=True);assert hit
