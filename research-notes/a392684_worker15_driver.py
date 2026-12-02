"""Parameter generator for order-k block certificates. Standard library only."""
from math import factorial,prod,lcm,gcd
from pathlib import Path
from functools import lru_cache
from itertools import product,combinations
import struct,gzip,sys,subprocess,time,json
BASE=Path(__file__).resolve().parent
PS=(2,3,5,7,11,13,17,19,23)
def primes(k):return [p for p in PS if p<k]
def divisors(c,k):
    ds=[1]
    for p in primes(k):
        q=1;old=ds[:]
        while c%p==0:c//=p;q*=p;ds.extend(q*v for v in old)
    assert c==1;return sorted(ds)
def vals(k):return [factorial(i)*factorial(k-1-i) for i in range(k)]
def cfg(k,H,I,pins,ns,tag):
    C=vals(k);D=[divisors(c,k) for c in C];ps=primes(k);I=list(I);assert 6<=len(I)<=8 and len(I)==len(set(I));K=max(ns)-1
    # Deterministic tables of d/H, flags for the two coarse owners; no factorial arithmetic in native engine.
    rows=[]
    for i in range(k):
        if i in I:continue
        ds=[d for d in D[i] if d%H==0 and d//H<=K and all(C[i]//d%p for p in ps[2:])];
        if i in pins:ds=ds[:pins[i]]
        rows.append((i,[(d//H,int(C[i]//d%2!=0)+2*int(C[i]//d%3!=0)) for d in ds]))
    def nums(a):return ' '.join(map(str,a))
    path=BASE/('a392684_worker15_'+tag+'.txt');lines=[nums((k,H)),nums(I),nums(ns)];
    for i,ds in rows:lines.append(nums([i]+[v for pair in ds for v in pair]))
    for t in range(35):
        for i in I:lines.append(nums([d for d in D[i] if d<H and all(C[i]//d%p for p in ps[4:]) and all((t+i)%p or C[i]//d%p for p in (5,7))]))
    path.write_text('\n'.join(lines)+'\n');return path

def read(k,path):
    with gzip.open(path,'rb') as f:
        def get():return struct.unpack('<i',f.read(4))[0]
        nk,H,n,lo,hi,w=(get() for i in range(6));assert nk==k
        rows=[int.from_bytes(f.read(w),'little') for i in range(k*k)];assert not f.read(1)
    return H,n,lo,hi,rows
@lru_cache(None)
def owners(k):
    M=prod(p**next(i for i in range(1,9) if p**i>=k) for p in (2,3));C=vals(k);out=[]
    for t in range(M,2*M):
        P=prod(range(t,t+k));out.append(tuple(tuple(i for i,c in enumerate(C) if P//(c*(t+i))%p) for p in (2,3)))
    return M,out

def gaps(k,path):
    H,n,lo,hi,rows=read(k,path);M,O=owners(k);mask=(1<<n)-1
    @lru_cache(None)
    def get(o):
        b=0
        for i,j in product(*o):b|=rows[i*k+j]
        res=0
        for z in range(-(-lo//H),(hi+1)//H):res|=b<<z
        return res
    bank=[get(o) for o in O];g=0;bytesrows=[]
    for u in range(M):
        b=0
        for j in range(k-1):b|=bank[(u-j)%M]>>(j*n)
        if n%8:raise ValueError("cell byte alignment required")
        bytesrows.append((mask&~b).to_bytes(n//8,"little"))
    return H,M,n,int.from_bytes(b"".join(bytesrows),"little")

def fold(x,w):
    y=0;mask=(1<<w)-1
    while x:y|=x&mask;x>>=w
    return y

def check(k,paths):
    G={}
    for p in paths:
        H,M,n,g=gaps(k,p);G[n]=g if n not in G else g&G[n];print('row',n,G[n].bit_count(),flush=True)
    for n,m in combinations(G,2):
        w=M*gcd(n,m);f=fold(G[n],w);v=fold(G[m],w)
        if not(f&v):print('PASS pair',n,m,'projections',f.bit_count(),v.bit_count(),'period',H*M*lcm(n,m));return n,m
    N=lcm(*G);print('common',N,flush=True)
    if M*N>300_000_000:return
    g=(1<<(M*N))-1
    for n,x in G.items():
        y=x;r=1;width=M*n;copies=N//n
        while 2*r<=copies:y|=y<<(width*r);r*=2
        y|=y<<((copies-r)*width);g&=y
        print('meet',n,g.bit_count(),flush=True)
        if not g:print('PASS portfolio');return True
    return False
if __name__=='__main__':
    if sys.argv[1]=='check':check(int(sys.argv[2]),[p for arg in sys.argv[3:] for p in sorted(BASE.glob(arg))]);sys.exit()
    k,H=map(int,sys.argv[1:3]);I=list(map(int,sys.argv[3].split(',')));pins=dict(tuple(map(int,s.split(':'))) for s in sys.argv[4].split(',') if s!='-');ns=list(map(int,sys.argv[5].split(',')));tag=sys.argv[6];p=cfg(k,H,I,pins,ns,tag);subprocess.run([str(BASE/'a392684_worker15_gen.exe'),str(p)],check=True);check(k,[p.with_suffix('.%d.gz'%n) for n in ns])


