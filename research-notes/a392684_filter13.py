"""Exact survivor pipeline with restartable local binary stages. A seed is
an exhaustive finite-period scan. Later stages lift every residual class, no
statistical sampling. The zero survivor condition, not the number of examples,
is the only tail-completion test. Standard-library Python, no formalization.
"""
from a392684_order_family import Family
from array import array
from math import lcm
from pathlib import Path
from functools import lru_cache
from time import monotonic
import os,sys,json,hashlib,struct
M=75600;a=22839;Q=35

def run(root,mode,e,f,cap,policy,prev=''):
    d=Path(root);d.mkdir(exist_ok=True);src=d/(prev+'.json');poltag=policy
    if policy.startswith('L'):
        from a392684_loose13 import Loose
        p=Loose(13,e);policy=policy[1:]
    else:p=Family(13,e)
    assert p.M==M;A=f*a;ts=monotonic()
    E={};owners=None
    if policy=='diag':owners=[(j,j) for j in range(13)]
    if policy.startswith('p'):
        ix,v=map(int,policy[1:].split('_'));E={ix:v};owners=[(ix,ix)]
    rows=p.compile([A],cap,owners,E);bank=p.bank(A,rows[A]);print('compiled',e,A,policy,round(monotonic()-ts,1),flush=True)
    tag=('_'.join((str(e),str(f),str(cap),poltag)));tag=tag if mode=='seed' else prev+'-'+tag
    dest=d/(tag+'.bin');meta=d/(tag+'.json');assert not meta.exists()
    tmp=d/(tag+'.tmp');first=None;ct=0;out=array('Q');dig=hashlib.sha256()
    def flush(file):
        nonlocal out
        raw=out.tobytes();dig.update(raw);file.write(raw);out=array('Q')
    with tmp.open('wb') as file:
        if mode=='seed':
            P=M*A
            for u in range(M):
                miss=bank(u)
                if miss:
                    for r,x in enumerate(miss):
                        while x:
                            bit=x&-x;x-=bit;n=u*A+r+Q*(bit.bit_length()-1);out.append(n);ct+=1
                            if first is None or n<first:first=n
                if len(out)>200000:flush(file)
        else:
            st=json.loads(src.read_text());P0=st['period'];P=lcm(P0,M*A);fn=d/(prev+'.bin');assert fn.stat().st_size==8*st['count']
            with fn.open('rb') as ff:assert hashlib.file_digest(ff,'sha256').hexdigest()==st['digest'] if hasattr(hashlib,'file_digest') else digestfile(fn)==st['digest']
            for lift in range(P//P0):
                base=lift*P0
                with fn.open('rb') as ff:
                    while chunk:=ff.read(8*65536):
                        ns=array('Q');ns.frombytes(chunk)
                        for x in ns:
                            n=base+x;u,r=divmod(n,A);mask=bank(u%M)
                            if mask and mask[r%Q]>>(r//Q)&1:
                                out.append(n);ct+=1
                                if first is None or n<first:first=n
                        if len(out)>200000:flush(file)
        flush(file)
    os.replace(tmp,dest);st=dict(tag=tag,period=P,count=ct,first=first,digest=dig.hexdigest());meta.write_text(json.dumps(st),encoding='utf8');print(st,'seconds',round(monotonic()-ts,1),flush=True)

def digestfile(fn):
    h=hashlib.sha256()
    with fn.open('rb') as f:
        while b:=f.read(1<<20):h.update(b)
    return h.hexdigest()
if __name__=='__main__':
    root,mode,e,f,cap,policy,*tail=sys.argv[1:];run(root,mode,int(e),int(f),int(cap),policy,*tail)
