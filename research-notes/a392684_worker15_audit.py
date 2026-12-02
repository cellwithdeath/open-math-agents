"""Alternative meet: byte-linear scan on final common period, no sparse path.
Reads regenerated cert files. Crops row at each actual offset; processes 8192-byte blocks.
"""
from a392684_worker15_driver import *

def audit(k,paths):
    gs=[];ns=[];H0=0;M0=0
    for p in paths:
        H,M,n,x=gaps(k,p);assert M0 in (0,M) and H0 in (0,H) and n%8==0;H0=H;M0=M;ns.append(n);w=n*M//8
        b=x.to_bytes(w,'little');assert w>=8192;gs.append((w,b+b[:8192]))
    P=M*lcm(*ns);count=0;first=None
    for j in range(0,P//8,8192):
        w=min(8192,P//8-j);v=(1<<(8*w))-1
        for q,b in gs:
            r=j%q;v&=int.from_bytes(b[r:r+w],'little');
            if not v:break
        if v:
            count+=v.bit_count();
            if first is None:first=8*j+(v&-v).bit_length()-1
    print('alternative common-period scan',P,'cells,',P*H0,'integers; missing',count,'first',first,flush=True);return count
if __name__=='__main__':
    k=int(sys.argv[1]);tag='a392684_worker15_cert%d'%k;ns=list(map(int,(BASE/(tag+'.txt')).read_text().splitlines()[2].split()));assert audit(k,[BASE/(tag+'.%d.gz'%n) for n in ns])==0
