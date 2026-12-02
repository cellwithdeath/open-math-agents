"""Replay the released k-intervals, including the geometric/scale side conditions.
Run: python a392684_cutoff_scan.py 1536 4294967295 rows.json
     python a392684_bin_audit.py rows.json [--replay]
Only the optional replay recomputes the packing bounds. Geometry uses rational
inequalities and integer bit lengths; no loops up to the largest order or total.
"""
import hashlib,json,sys
from fractions import Fraction as F
from pathlib import Path
from bisect import bisect_right
from a392684_stratified import loglo,S,ceilq,finite_pi_data,site_count
DIGEST='4258840bd7e2cf7e02bb9f835ac08384422aa6f786ba4e91ae07e22e7d7611d2'

def audit(rows,replay=False):
    nxt=1536;wide_count=0
    for lo,hi,z,dep,tight,b,s,L,t in rows:
        assert lo==nxt and lo<=hi and z in (0,8) and t==2 and b>=1
        nxt=hi+1; lg=F(loglo(lo),S); ug=F(loglo(hi)+1,S)
        pr=(F(bisect_right(finite_pi_data(),hi),lo) if hi<=2**21 else
            F(1,256)+(2+(ug+3)/lo)/(lg-8))
        rho=(1-pr)/2-F(4,lo); m=(lo-1)//4
        # Lower ratios for r/k, d/k; explicit finite radix list may be shorter.
        central=rho/2-pr-F(2,lo); rr=rho
        if hi<=65536:
            rp=(lo-bisect_right(finite_pi_data(),hi)-6)//2
            rr=min(rr,F(rp,hi));central=min(central,F(rp-2,2*hi)-pr)
        assert rr-F(1,lo)>=F(1,8)+pr+F(10,lo)
        # Actual last radix is m for the explicit bank and floor((k-1)/4)
        # for the analytic bank. The latter need not exceed hi/5 at k=lo.
        assert (hi>65536 or 5*m>=hi) and lo>=1536
        wide=central*(F(3,4)-F(1,m))>F(1,2)*(F(1,128)+F(5,m)+F(1,lo))+F(1,lo)
        wide_count+=int(wide); k=lo; upperA=1+(F(1,4) if wide else F(1,16))+F(4,m)+F(1,k)
        assert upperA<F(128,100)
        if not wide:
            # Designated endpoints are each at least k/16 from the center;
            # mass outside one W is bounded by (upperA-1)W.
            assert F(1,16)-(upperA-1)/2>upperA/(2*k)
        # Since W>2^(2k), geometric rounding terms 4k/W<1/k and
        # H/A<1/1000 hold by comparing bit exponents on the entire bin.
        assert 2*lo>10+4*ug+z and 2*lo>2*ug+2
        # Number of f integers is at least width/(2G)-1. Normalize to
        # H/k; k/H<=1/k^3. Ceil G contributes a factor <1.001.
        c=F(1,2)+F(1,k) if wide else F(1)
        width=F(24,100) if wide else F(1,33)
        assert width/(2*F(1001,1000)*c*upperA)-F(1,k**3)>F(1,6 if wide else 160)
        # With X^2<H/k, log2(128 H k^2 X) <=7+1.5z+7.5 log2 k.
        assert 7+F(3*z,2)+F(15,2)*ug<F(lo,2)
        nr=ceilq(9*ug.numerator,ug.denominator)+2
        assert (lo-2-ug)/ug>=nr and nr*8<lo and F(lo,72)>=ug+1
        # log C >= (k-1)(log k-log 6), log A<=1+k(log k-2)/2.
        # Divide by k first, then use the indicated worst bin endpoints.
        assert (1-F(1,lo))*(lg-3)>(8+ug)/lo+(ug-2)/2+F(1,8)
        if replay:
            ok,stats=site_count(lo,hi,4,dep,z,bool(tight))
            assert ok and tuple(stats)==(b,s,L,t),(lo,hi,stats)
    assert nxt==2**32 and len(rows)==340
    return wide_count

if __name__=='__main__':
    raw=Path(sys.argv[1]).read_bytes();assert hashlib.sha256(raw).hexdigest()==DIGEST
    w=audit(json.loads(raw),'--replay' in sys.argv[2:]);print('PASS 340 adjacent bins; wide:',w,'basic:',340-w,'packing replay:', '--replay' in sys.argv[2:])
