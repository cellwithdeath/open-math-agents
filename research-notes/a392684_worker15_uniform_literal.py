from a392684_worker15_uniform import *
from a392684_worker15_literal import solve

def test():
    c0=vals(15);ds={i:[d for d in divisors(c0[i],15) if d<H] for i in I};moments=[lo,(lo+hi)//2,hi];fine={b:solve(I,ds,H,b) for b in moments};assert all(fine.values())
    for k in range(15,26):
        C=vals(k);U=uniform(k);O=[i for i in range(k) if i not in I];T=U['guaranteedStartModulus'];t=10**8*T+17
        while True:
            P=prod(range(t,t+k));
            if all(any((i in O or c%p) and P//(c*(t+i))%p for i,c in enumerate(C)) for p in primes(k)):break
            t+=1
        for b in moments:
            xs=[(fine[b][i] if i in I else C[i])*(t+i) for i in range(k)];assert min(xs)>0 and lcm(*xs)==P and sum(xs)==t*U['slope']+U['coarseMoment']+b
    print('PASS: 33 full sum/LCM/product checks, k=15..25')
if __name__=='__main__':test()
