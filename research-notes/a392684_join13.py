"""Exact meet of two validated survivor tables, on a common period."""
from a392684_filter13 import digestfile
from pathlib import Path
from array import array
from math import lcm
import json,sys

def join(root,left,right,tag):
 d=Path(root);A,B=[json.loads((d/(s+'.json')).read_text()) for s in (left,right)];F,G=[d/(s+'.bin') for s in (left,right)]
 assert digestfile(F)==A['digest'] and digestfile(G)==B['digest'];a,b=A['period'],B['period'];P=lcm(a,b);z=array('Q');z.frombytes(G.read_bytes());assert len(z)==B['count'];test=set(z);del z
 v=array('Q');v.frombytes(F.read_bytes());assert len(v)==A['count'];out=array('Q',(q for j in range(P//a) for x in v if (q:=j*a+x)%b in test));f=d/(tag+'.bin')
 with f.open('xb') as file:out.tofile(file)
 st=dict(tag=tag,period=P,count=len(out),first=min(out) if out else None,digest=digestfile(f));(d/(tag+'.json')).write_text(json.dumps(st));print(st,flush=True)
if __name__=='__main__':join(*sys.argv[1:])
