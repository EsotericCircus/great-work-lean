"""Integer-only check of the exported ages, folding receiver and clock collisions.
Run with Python 3.12 and Eighteenth-Ages.csv alongside this script.
"""
import csv
from pathlib import Path
from fractions import Fraction as F
from collections import defaultdict,Counter

if not __debug__:
    raise RuntimeError("Run without -O")
N=10**104
W=10**140


def fixed(t):
    a,b=t.split(".")
    assert len(b)==104
    return int(a+b)


def folded(n,d,k):
    for _ in range(k):
        n,d=n*n-2*d*d,d*d
    return n,d


def sign(n):
    return (n>0)-(n<0)


def control_endpoint(n,seq,level):
    # Integer product divided by 10^192 and enclosed with outward rounding.
    v=1
    for t in seq:
        v*=300*n-(2*t-549)*N
    d=N**88*10**192
    a,b=v*W//d,-((-v*W)//d)
    for _ in range(4):
        lo=0 if a<=0<=b else min(a*a,b*b)
        hi=max(a*a,b*b)
        a,b=lo//W-2*W,-((-hi)//W)-2*W
    assert a>W*level or b<W*level
    return sign(a-W*level)


with Path(__file__).with_name("Eighteenth-Ages.csv").open(encoding="utf8") as stream:
    ages=defaultdict(list)
    for row in csv.DictReader(stream):
        key=row["side"]
        l,h=fixed(row["lower_ticks"]),fixed(row["upper_ticks"])
        assert int(row["age_rank"])==1+len(ages[key]) and 0<l<=h and h-l<10000
        if ages[key]:
            assert ages[key][-1][1]<l
        ages[key].append((l,h))

assert sum(map(len,ages.values()))==7248
assert set(ages)=={"U","V","plus","minus","directU","directV","Pplus","Pminus","Qminus"}
for k in ("U","V"):
    assert len(ages[k])==88 and all(a==b and a%N==0 for a,b in ages[k])
U,V=[[a//N for a,b in ages[k]] for k in ("U","V")]
gap=151182762113242666663039991808000000
assert [sum(t**i for t in U)-sum(t**i for t in V) for i in range(17)]==[0]*16+[gap]


def poly_sign(k,n):
    if k in ("plus","minus","directU","directV"):
        h,d=folded(n,N,4)
        if k in ("plus","minus"):
            return sign(h-d if k=="plus" else h+d)
        val=1
        for t in U if k=="directU" else V:
            val*=sign(300*h-(2*t-549)*d)
        return val
    return control_endpoint(n,V if k=="Qminus" else U,1 if k=="Pplus" else -1)


for k,T in ages.items():
    if k in ("U","V"):
        continue
    assert len(T)==(16 if k in ("plus","minus") else 1408)
    for l,h in T:
        assert N<l<=h<5*N
        assert poly_sign(k,l-3*N)*poly_sign(k,h-3*N)<=0
    print("Disjoint root brackets",k,len(T))


def receiver(seq,q):
    a=sum(seq)
    b=q*len(seq)
    nums=[t*len(seq)-a for t in seq]
    assert max(map(abs,nums))<=2*b
    return F(sum(folded(t,b,8)[0] for t in nums),len(nums)*b**256)


for q in (10**6,10**8):
    for seq,k in ((U,"directU"),(V,"directV")):
        raw=[]
        for lo,hi in ages[k]:
            t=(lo*q+N//2)//N
            assert (hi*q+N//2)//N==t
            raw.append(t)
        value=receiver(raw,q)
        assert value==receiver([1234567899-v for v in raw],q)
        expected=F(sum(folded(2*t-549,300,4)[0] for t in seq),88*300**16)
        assert abs(value-expected)<=F(256**2,q)
        print("Grid",q,k,"measured",float(value),"ideal",float(expected))
        if q==10**8:
            assert F(gap,88*150**16)>F(2*256**2,q)
# Retain multiplicities when several events coincide in phase.
for m in (418,437,552):
    a=Counter(u%m for u in U)
    b=Counter(v%m for v in V)
    overlaps=Counter()
    for u,c in a.items():
        for v,d in b.items():
            overlaps[(u-v)%m]+=min(c,d)
    print("Period",m,"distinct U,V",len(a),len(b),"shared, maximum",overlaps[0],max(overlaps.values()))
    assert max(overlaps.values())==(40 if m==437 else 39)
def four_step(seq,bins):
    n=len(seq)
    mid=sum(seq)
    out=Counter()
    for t in seq:
        h,d=folded(t*n-mid,n*bins,4)
        # Recover the nearest integer source label using y=300*C16.
        j=(300*h+550*d)//(2*d)
        assert abs(300*h-(2*j-549)*d)<d
        out[j]+=1
    return out


for k,T in [("directU",U),("directV",V)]:
    bins=100000
    raw=[]
    for lo,hi in ages[k]:
        t=(lo*bins+N//2)//N
        assert (hi*bins+N//2)//N==t
        raw.append(t)
    expected=Counter({t:16 for t in T})
    assert four_step(raw,bins)==four_step([983721-v for v in raw],bins)==expected
    assert 300*256<bins
    print(k,"four-step recovery at 100000 bins/tick",len(expected),"labels each with 16 flashes")

print("Independent receiver passed")
