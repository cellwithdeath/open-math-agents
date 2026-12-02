"""Exact dense/sparse CRT meet. All copies are lifted on each period change."""
from a392684_worker15_driver import *
from array import array

def indexes(x):
    a=x.to_bytes((x.bit_length()+7)//8,'little');out=array('Q')
    for j in range(0,len(a),256):
        b=int.from_bytes(a[j:j+256],'little')
        while b:
            t=b&-b;out.append(j*8+t.bit_length()-1);b-=t
    return out

def query_row(k,path):
    with gzip.open(path,'rb') as f:
        dim,H,n,lo,hi,w=struct.unpack('<6i',f.read(24));assert dim==k
        raw=[f.read(w) for _ in range(k*k)];assert all(len(a)==w for a in raw) and not f.read(1)
    M,O=owners(k);bits=((hi+1)//H)-(-(-lo//H));base=-(-lo//H);assert 0<bits<=16;mask=(1<<bits)-1
    @lru_cache(None)
    def union(o):
        b=0
        for i,j in product(*o):b|=int.from_bytes(raw[i*k+j],'little')
        return b.to_bytes(w+3,'little')
    banks=[union(o) for o in O];js=sorted(range(k-1),key=lambda j:abs(2*j-k+1));
    def misses(x):
        u,v=divmod(x,n)
        for j in js:
            high=v+j*n-base;pos=high-(bits-1)
            if pos<0:
                if high>=0 and ((banks[(u-j)%M][0]|(banks[(u-j)%M][1]<<8))&((1<<(high+1))-1)):return False
                continue
            a,r=divmod(pos,8);b=banks[(u-j)%M];z=int.from_bytes(b[a:a+3],'little')
            if (z>>r)&mask:return False
        return True
    return H,n,M,misses

def run(k,paths):
    P=1;dense=1;sparse=None;size=1;H0=None;counts=[]
    for path in paths:
        n=int(path.name.split(".")[-2]);M=owners(k)[0];quick=sparse is not None and len(sparse)*(lcm(M*n,P)//P)<50000
        if quick:H,n,M,miss=query_row(k,path)
        else:H,M,n,x=gaps(k,path)
        assert H0 in (None,H);H0=H;q=M*n;p=lcm(q,P)
        if sparse is not None:
            raw=None if quick else x.to_bytes(q//8,'little');out=array('Q')
            for off in range(0,p,P):
                for r in sparse:
                    z=off+r;i=z%q
                    if (miss(i) if quick else raw[i>>3]&(1<<(i&7))):out.append(z)
            sparse=out;size=len(out)
        else:
            # Byte repetition rather than division of two huge integers.
            assert p<=700_000_000 and q%8==0
            full=x.to_bytes(q//8,'little')*(p//q);y=int.from_bytes(full,'little');del full
            if P==1:dense=y
            else:dense=int.from_bytes(dense.to_bytes(P//8,'little')*(p//P),'little')&y
            size=dense.bit_count()
            if size<=600000:sparse=indexes(dense);dense=None
        P=p;counts.append(size);print(path.name,'period',P,'cells',size,'first',((sparse[0] if sparse else None) if sparse is not None else (dense&-dense).bit_length()-1),flush=True)
        if not size:break
    return P,size,counts
if __name__=='__main__':run(int(sys.argv[1]),[p for arg in sys.argv[2:] for p in sorted(BASE.glob(arg))])

