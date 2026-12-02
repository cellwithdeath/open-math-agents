from a392684_worker15_driver import *
import gc

def combined(k,paths,N):
    G={};hh=None
    for p in paths:
        n=int(p.name.split('.')[-2]);
        if N%n:continue
        H,M,n,g=gaps(k,p);assert hh==None or hh==H;hh=H
        G[n]=g if n not in G else G[n]&g
    # Rows of N cells; precompute periodic masks with chunk units equal to gcd of selected slopes.
    if not G:return
    order=sorted(G,key=lambda n:G[n].bit_count()/n);rows={};counts=[0]*len(order);first=None
    for n,g in G.items():
        step=(n+7)//8;assert n%8==0
        b=g.to_bytes(step*M,'little');rows[n]=[b[i*step:(i+1)*step] for i in range(M)]
    yy=(1<<N)-1;print('begin',N,order,flush=True)
    for u in range(M):
        x=yy
        for j,n in enumerate(order):
            f=N//n;pos=(u*f)%M;a=rows[n];x&=int.from_bytes(b''.join(a[(pos+i)%M] for i in range(f)),'little');counts[j]+=x.bit_count()
            if not x:break
        if x and first==None:first=u*N+(x&-x).bit_length()-1
    print('N, M, cumulative holes, first uncovered cell',N,M,counts,first,flush=True);return counts[-1]
if __name__=='__main__':
    k,N=map(int,sys.argv[1:3]);combined(k,[p for arg in sys.argv[3:] for p in sorted(BASE.glob(arg))],N)
