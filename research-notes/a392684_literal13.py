from math import lcm,prod,factorial
from itertools import product
from a392684_order_family import Family,slots
from a392684_loose13 import Loose

def reconstruct(p,A,cap,policy,n):
    pin={6:p.C[6]} if policy=='pin' else {}
    Q=p.Q;C=p.C;e=p.e
    for sign in (1,-1):
      u,r=divmod(sign*n,A)
      for j in (6,5,7,4,8,3,9,2,10,1,11,0):
        t=u-j;B=A*j+r;T=(t%p.M)+p.M;P=prod(range(T,T+13));full={q:[i for i,c in enumerate(C) if P//((T+i)*c)%q] for q in (2,3,5)}
        allowed5=[None] if any(i in p.outer for i in full[5]) else full[5]
        for i2,i3,i5 in product(full[2],full[3],allowed5):
          if policy=='pin' and (i2,i3)!=(6,6):continue
          ds=[[d for d in ((pin[i],) if i in pin else opts) if d<=A and (i!=i2 or c//d%2) and (i!=i3 or c//d%3) and (i!=i5 or c//d%5) and (i!=e or d<=cap) and (i not in (5,e) or (T+i)%7 or c//d%7)] for i,(opts,c) in enumerate(zip(p.opt,C))];
          if not all(ds) or sum(map(min,ds))>A:continue
          lim=(A-sum(pin.values()))//Q;dp=[[1]+[0]*lim]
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
             if rr or v or min(b,s)<0 or s>lim or not (dp[-1][s]>>b)&1:continue
             co={e:x,5:y,6:z}
             for ix in reversed(range(len(p.outer))):
                h=p.outer[ix]
                for d in ds[h]:
                    v=d//Q
                    if s>=v and b>=h*v and (dp[ix][s-v]>>(b-h*v))&1:break
                else:raise AssertionError('no predecessor')
                co[h]=d;s-=v;b-=h*v
             assert s==b==0
             if sign<0:t=-t-12;co={i:co[12-i] for i in range(13)}
             xs=[co[i]*(t+i) for i in range(13)]
             assert t>0 and min(xs)>0 and sum(xs)==n and lcm(*xs)==prod(range(t,t+13));return t,xs
    return None


if __name__=='__main__':
    p=Family(13,1);C=p.C;checks=0
    for T in range(1,p.M+1):
        P=prod(range(T,T+13))
        for q,mod,tab in zip((2,3,5),p.mods,p.tabs):
            assert tab[T%mod]==sum(1<<i for i,c in enumerate(C) if P//((T+i)*c)%q);checks+=1
    print('PASS',checks,'direct canonical-owner masks',flush=True)
    N=207195408000*10**10
    for Cls,e,f,cap,kind,rr in [(Loose,1,24,6000,'pin',0),(Loose,1,30,3500,'pin',114993),(Loose,2,30,6000,'pin',2959779941),(Loose,3,30,6000,'pin',2959781397),(Loose,4,30,6000,'pin',2959781642),(Loose,4,30,6000,'pin',-2959781642),(Family,1,4,2800,'all',7654321)]:
        hit=reconstruct(Cls(13,e),22839*f,cap,kind,N+rr);print('direct LCM',rr,'slope',22839*f,'witness?',bool(hit),flush=True);assert hit
