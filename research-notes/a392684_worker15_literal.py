"""Recover actual order-k positive parts and directly check sum and LCM/product.
Uses a certified (fixed six-port) row only to choose a target; the final equality
is checked on the actual integer start, not on representatives of a period.
"""
from a392684_worker15_driver import *

def params(path):
    lines=path.read_text().splitlines();k,H=map(int,lines[0].split());I=list(map(int,lines[1].split()));O=sorted(set(range(k))-set(I));assert len(I)==6
    G={}
    for s in lines[3:3+len(O)]:
        q=list(map(int,s.split()));G[q[0]]=list(zip(q[1::2],q[2::2]))
    return k,H,I,O,G

def solve(I,opts,S,B):
    # Leave two variables with the largest domains for the unique linear solve.
    keys=sorted(I,key=lambda i:len(opts[i]));T=[set(opts[i]) for i in keys];L=len(keys)
    mn=[sum(min(opts[i]) for i in keys[j:]) for j in range(L)];mx=[sum(max(opts[i]) for i in keys[j:]) for j in range(L)]
    bm=[sum(i*min(opts[i]) for i in keys[j:]) for j in range(L)];bx=[sum(i*max(opts[i]) for i in keys[j:]) for j in range(L)]
    def rec(j,s,b):
        if not(mn[j]<=s<=mx[j] and bm[j]<=b<=bx[j]):return
        i=keys[j]
        if j==L-2:
            z=keys[j+1];y,r=divmod(b-i*s,z-i);x=s-y
            if not r and x in T[j] and y in T[j+1]:return {i:x,z:y}
        else:
            for d in opts[i]:
                if s-d<mn[j+1]:break
                v=rec(j+1,s-d,b-i*d)
                if v:v[i]=d;return v
    return rec(0,S,B)

def witness(N,path,ns):
    k,H,I,O,G=params(path);C=vals(k);D=[divisors(c,k) for c in C];M,own=owners(k)
    for n in ns:
        _,_,lo,hi,rows=read(k,path.with_suffix('.%d.gz'%n));A=n*H;u=N//A
        for j in range(k-1):
            t=u-j
            if t<1:continue
            B=N-A*t;a,b=own[t%M];P=prod(range(t,t+k))
            for i2,i3 in product(a,b):
                raw=rows[i2*k+i3]
                for h in range(-(-lo//H),(hi+1)//H):
                    m=B//H-h
                    if m<0 or not ((raw>>m)&1):continue
                    ds={i:[s for s,f in G[i] if (i!=i2 or f&1) and (i!=i3 or f&2)] for i in O}
                    assert all(ds.values());co=solve(O,ds,n-1,m);assert co
                    fs={i:[d for d in D[i] if d<H and all(C[i]//d%p for p in primes(k)[4:]) and all((t+i)%p or C[i]//d%p for p in [5,7])] for i in I}
                    fi=solve(I,fs,H,B-H*m);assert fi
                    d=[fi[i] if i in I else H*co[i] for i in range(k)];xs=[v*(t+i) for i,v in enumerate(d)];assert min(xs)>0 and sum(xs)==N and lcm(*xs)==P
                    return dict(k=k,n=N,t=t,slope=A,coefficients=d,parts=xs,lcm=P)
    raise AssertionError(N)
if __name__=='__main__':
    path=BASE/'a392684_worker15_cert15.txt';ns=[30240,24192,20160,40320,17280];period=12600*432*120960
    for n in [10461394944729,period*10**8,period*10**8+12599]:print(json.dumps(witness(n,path,ns)),flush=True)
