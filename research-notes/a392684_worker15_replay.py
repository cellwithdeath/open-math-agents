from a392684_worker15_driver import *
from a392684_worker15_meet import combined
from tempfile import TemporaryDirectory
import os,shutil

def finite(k):
    def primeparts(k):
        fact=factorial(k);a=[]
        for p in range(2,k+1):
            if fact%p:continue
            q=1
            while fact%p==0:fact//=p;q*=p
            a.append(q)
        assert fact==1;return a
    K=factorial(k);J=K*(k+1);a=sorted(primeparts(k));first=k+sum(q-1 for q in a);rows=[]
    def add(m,z):
        assert lcm(*z)==factorial(m);s=k-len(z);rows.append((sum(z)+s,sum(z)+factorial(m)//factorial(m-s)-1))
    while len(a)>=2:
        add(k,a);a=sorted([a[0]*a[1]]+a[2:])
    B,C=primeparts(k+1)[:2];
    for z in ([B,J//B],[B,J//8],[B,J//4],[C,J//3]):add(k+1,z)
    edge=first-1
    for lo,hi in sorted(rows):assert first<=lo<=edge+1 and hi>=lo;edge=max(edge,hi)
    return first,edge

def replay(k,H,I,pins,ns,expected,engine,tag):
    assert __debug__;src=BASE/('a392684_worker15_'+engine+'.cs');exe=BASE/('a392684_worker15_'+tag+'.exe');cs=shutil.which('csc') or str(Path(os.environ['WINDIR'])/'Microsoft.NET/Framework64/v4.0.30319/csc.exe');subprocess.run([cs,'/nologo','/optimize+','/out:'+str(exe),str(src)],check=True)
    path=cfg(k,H,I,pins,ns,tag);env=os.environ.copy();env.pop('A392684_FINE',None);subprocess.run([str(exe),str(path)],check=True,env=env)
    paths=[path.with_suffix('.%d.gz'%n) for n in ns];a,b=finite(k);assert b>=(k-1)*H*max(ns)-1
    M=owners(k)[0];N=lcm(*ns);print('finite',a,b,'positive starts from',(k-1)*H*max(ns),'integer period',H*M*N,flush=True)
    for p in paths:
        _,_,lo,hi,_=read(k,p);assert (lo,hi)==expected
    if k==15:assert combined(k,paths,N)==0
    else:
        from a392684_worker15_sparse import run
        # Period lifts must be exact even after switching to sparse cells.
        P,count,_=run(k,paths);assert count==0 and (N*M)%P==0
    print('PASS iff n >=',a,flush=True)
if __name__=='__main__':
    if not __debug__:raise RuntimeError('disable -O')
    if sys.argv[1:]==['16']:
        replay(16,25200,[4,5,6,9,10,11],{0:8,15:8,1:20,14:20},[161280,181440,145152,120960,103680,96768,90720,80640,72576,69120,60480,53760,51840,166320,177408,152064,190080,147840,197120,142560,199584],(128635,249365),'gen','cert16')
    else:replay(15,12600,[3,4,5,9,10,11],{0:5,14:5},[17280,20160,24192,30240,40320],(53371,123029),'gen','cert15')

