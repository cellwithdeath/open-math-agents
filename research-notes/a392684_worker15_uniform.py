"""One fixed fine-block contract valid for every order 15..25. This proves
families of covered intervals, NOT that the rows meet to a complete tail."""
from a392684_worker15_driver import *
from fractions import Fraction
I=(3,4,5,9,10,11);H=12600;lo,hi=53371,123029

def uniform(k):
    C=vals(k);old=vals(15);assert all(C[i]%old[i]==0 for i in I);O=sorted(set(range(k))-set(I));assert all(C[i]%H==0 for i in O)
    # A simple realizable demonstration slope: d_i=C_i at every coarse slot.
    # The contract also applies to smaller choices if the actual p-owners retain p.
    A=sum(C[i] for i in O)+H;B=sum(i*C[i] for i in O);counts=[]
    for p in primes(k):
        T=p
        while T<k:T*=p
        yes=[]
        for t in range(T,2*T):
            P=prod(range(t,t+k));legal=[i for i,c in enumerate(C) if P//(c*(t+i))%p];assert legal
            if any(i in O or C[i]%p for i in legal):yes.append(t%T)
        assert 0 in yes;counts.append((p,len(yes),T))
    ratio=prod(Fraction(a,b) for p,a,b in counts);T=prod(b for p,a,b in counts)
    return dict(k=k,H=H,slope=A,coarseMoment=B,interval=[lo,hi],guaranteedStartModulus=T,guaranteedStartResidues=prod(a for p,a,b in counts),fraction=str(ratio),perPrime=counts)
if __name__=='__main__':
    assert __debug__
    for k in range(15,26):print(json.dumps(uniform(k)),flush=True)
