"""Independent integer-only check of the age intervals and the 225 receiver.
Run with Python 3.12 in the directory containing Seventeenth-Ages.csv.
"""
import csv
from collections import Counter, defaultdict
from pathlib import Path
from fractions import Fraction as F

if not __debug__:
    raise RuntimeError("Run without -O")
N=10**55
Q=10**8


def fixed(text):
    a,b=text.split(".")
    assert len(b)==55
    return int(a+b)


def mode(k,n,d):
    """d^k C_k(n/d), evaluated via integer arithmetic."""
    a,b=2,n
    for _ in range(1,k):
        a,b=b,n*b-d**2*a
    return b


def product(n,seq):
    p=1
    for v in seq:
        p*=300*n-(2*v-505)*N
    return p


with Path(__file__).with_name("Seventeenth-Ages.csv").open(encoding="utf8") as f:
    ages=defaultdict(list)
    for row in csv.DictReader(f):
        key=row["side"]
        lo,hi=fixed(row["lower_ticks"]),fixed(row["upper_ticks"])
        assert int(row["age_rank"])==1+len(ages[key]) and 0<lo<=hi and hi-lo<100
        if ages[key]:
            assert ages[key][-1][1]<lo
        ages[key].append((lo,hi))


assert sum(map(len,ages.values()))==4034
assert set(ages)=={"A","B","plus","minus","directA","directB","Pplus","Pminus","Qminus"}
for key in ("A","B"):
    assert len(ages[key])==52 and all(lo==hi and lo%N==0 for lo,hi in ages[key])
A,B=[[lo//N for lo,hi in ages[k]] for k in ("A","B")]
gap=214748241638128787873636352000000
assert [sum(i**k for i in B)-sum(j**k for j in A) for k in range(16)]==[0]*15+[gap]


def sign_test(k,n):
    if k in ("plus","minus"):
        return mode(15,n,N)-(1 if k=="plus" else -1)*N**15
    if k.startswith("direct"):
        h=300*mode(15,n,N)
        val=1
        for t in A if k=="directA" else B:
            val*=1 if h>(2*t-505)*N**15 else (-1 if h<(2*t-505)*N**15 else 0)
        return val
    d=10**112*N**52
    # C15 = C3 after C5.
    h=mode(5,product(n,B if k=="Qminus" else A),d)
    return h*(h*h-3*d**10)-(1 if k=="Pplus" else -1)*d**15


for key,T in ages.items():
    if key in ("A","B"):
        continue
    assert len(T)==(15 if key in ("plus","minus") else 780)
    for lo,hi in T:
        assert N<lo<=hi<5*N
        v=sign_test(key,lo-3*N)
        w=sign_test(key,hi-3*N)
        assert v==0 or w==0 or (v<0)!=(w<0)
    print("Disjoint positive root brackets",key,len(T))


def rounded(seq):
    out=[]
    for lo,hi in seq:
        a=(lo*Q+N//2)//N
        assert a==(hi*Q+N//2)//N
        out.append(a)
    return out


def receiver(seq):
    # Unwrapped readings, one unknown translation, no missing flashes.
    m=sum(seq)
    d=Q*len(seq)
    nums=[len(seq)*t-m for t in seq]
    assert max(map(abs,nums))<=2*d
    return F(sum(mode(225,n,d) for n in nums),len(seq)*d**225)



for key,side in [("directA",A),("directB",B)]:
    seq=rounded(ages[key])
    value=receiver(seq)
    assert value==receiver([123456789+t for t in seq])
    assert value==-receiver([123456789-t for t in seq])
    expected=F(sum(mode(15,2*v-505,300) for v in side),52*300**15)
    assert abs(value-expected)<=F(225**2,Q)
    assert (value>0)==(key=="directB")
    print("Measured at 100 million bins/tick",key,float(value),"theory",float(expected))
assert F(gap,52*150**15)>F(2*225**2,Q)
for a,b in [("directA","directB"),("Pplus","Qminus"),("Pplus","Pminus")]:
    L,R=Counter(rounded(ages[a])),Counter(rounded(ages[b]))
    for direction in (1,-1):
        offsets=Counter()
        for x,c in L.items():
            for y,d in R.items():
                offsets[x-direction*y]+=min(c,d)
        print("Max overlap at 100 million bins/tick",a,b,direction,max(offsets.values()))
print("Independent receiver passed")
