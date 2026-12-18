"""Independent integer-only check of the age intervals and the 196 receiver.
Run with Python 3.12 in the directory containing Sixteenth-Ages.csv.
"""
import csv
from collections import Counter, defaultdict
from pathlib import Path
from fractions import Fraction as F

if not __debug__:
    raise RuntimeError("Run without -O")
N=10**44
Q=10**6


def fixed(text):
    a,b=text.split(".")
    assert len(b)==44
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
        p*=200*n-(2*v-355)*N
    return p


with Path(__file__).with_name("Sixteenth-Ages.csv").open(encoding="utf8") as f:
    ages=defaultdict(list)
    for row in csv.DictReader(f):
        key=row["family"] if row["family"]!="integer32" else row["side"]
        lo,hi=fixed(row["lower_ticks"]),fixed(row["upper_ticks"])
        assert int(row["age_rank"])==1+len(ages[key]) and 0<lo<=hi and hi-lo<100
        if ages[key]:
            assert ages[key][-1][1]<lo
        ages[key].append((lo,hi))

assert sum(map(len,ages.values()))==2332
assert set(ages)=={"U","V","plus14","minus14","directU","directV","Pplus","Pminus","Qminus"}
for key in ("U","V"):
    assert len(ages[key])==32 and all(lo==hi and lo%N==0 for lo,hi in ages[key])
U,V=[[lo//N for lo,hi in ages[k]] for k in ("U","V")]
gap=95443662950279461277171712000
assert [sum(i**k for i in U)-sum(j**k for j in V) for k in range(15)]==[0]*14+[gap]


def sign_test(k,n):
    if k in ("plus14","minus14"):
        return mode(14,n,N)-(1 if k=="plus14" else -1)*N**14
    if k.startswith("direct"):
        z=200*mode(14,n,N)
        val=1
        for t in U if k=="directU" else V:
            val*=z-(2*t-355)*N**14
        return val
    d=10**63*N**32
    return mode(14,product(n,V if k=="Qminus" else U),d)-(1 if k=="Pplus" else -1)*d**14


for key,T in ages.items():
    if key in ("U","V"):
        continue
    assert len(T)==(14 if key.endswith("14") else 448)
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
    return F(sum(mode(196,n,d) for n in nums),len(seq)*d**196)


for key,side in [("directU",U),("directV",V)]:
    seq=rounded(ages[key])
    value=receiver(seq)
    assert value==receiver([123456789-t for t in seq])
    expected=F(sum(mode(14,2*v-355,200) for v in side),32*200**14)
    assert abs(value-expected)<=F(196**2,Q)
    assert (value>F(17,100))==(key=="directU")
    print("Measured at 1 million bins/tick",key,float(value),"theory",float(expected))
assert F(gap,32*100**14)>F(2*196**2,Q)
for a,b,expected in [("directU","directV",3),("Pplus","Qminus",117),("Pplus","Pminus",282)]:
    A,B=Counter(rounded(ages[a])),Counter(rounded(ages[b]))
    offsets=Counter()
    for x,c in A.items():
        for y,d in B.items():
            offsets[x-y]+=min(c,d)
    assert max(offsets.values())==expected
    print("Max overlap at 1 million bins/tick",a,b,expected)
print("Independent receiver passed")
