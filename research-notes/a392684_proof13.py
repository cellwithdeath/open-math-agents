"""End-to-end k=13 residue proof. Always constructs working tables from scratch.
Use ordinary Python with assertions enabled; depending on machine allow several
minutes and 1 GB free scratch space. No network, Lean, or external packages.
"""
from a392684_filter13 import run
from a392684_join13 import join
from tempfile import TemporaryDirectory
from pathlib import Path
from math import factorial,lcm
import json,gc

def prove13(root):
 def row(prev,e,f,c,policy,expected):
    run(root,'stage' if prev else 'seed',e,f,c,policy,prev);tag='-'.join(t for t in (prev,f'{e}_{f}_{c}_{policy}') if t)
    st=json.loads((Path(root)/(tag+'.json')).read_text());assert st['count']==expected;gc.collect();return tag
 S=row('',1,4,2800,'all',39748605)
 S=row(S,0,2,2000,'all',8721735);S=row(S,2,4,2600,'all',2524503)
 B=row(S,1,6,1200,'all',2185273)
 C=row(S,1,24,6000,'Lp6_518400',3681192);C=row(C,1,4,8000,'Lall',1248768)
 join(root,C,B,'J');D='J';assert json.loads((Path(root)/'J.json').read_text())['count']==406984
 for e,cap,expected in [(1,3500,313764),(2,6000,35116),(3,6000,1176),(4,6000,0)]:D=row(D,e,30,cap,'Lp6_518400',expected)
 st=json.loads((Path(root)/(D+'.json')).read_text());assert st['period']==207195408000 and st['count']==0
 z=[1024,243,25,7,11,13];assert lcm(*z)==factorial(13)
 lo=sum(z)+13-len(z);hi=sum(z)+factorial(13)//factorial(len(z))-1;assert (lo,hi)==(1330,8649962) and hi>=12*(30*22839)-78
 print('PASS: all period classes, positive-start and prefix join; k=13 iff n>=1330',flush=True)
if __name__=='__main__':
 with TemporaryDirectory(prefix='a392684-k13-') as root:prove13(root)
