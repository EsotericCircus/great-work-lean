"""Independent integer-only test of the exported data. No analytical solver imports."""
from collections import Counter, defaultdict
from fractions import Fraction
import csv
from pathlib import Path

if not __debug__:
    raise RuntimeError("Enable assertions")
N=10**170

def exact(s):
    a,b=s.split(".")
    assert len(b)==170
    return int(a+b)

def mode(x,d):
    # Return d^17 C_17(x/d).
    a,b=2,x
    for _ in range(16):
        a,b=b,x*b-d*d*a
    return b

records=defaultdict(list)
with Path(__file__).with_name("Nineteenth-Ages.csv").open(encoding="utf8") as f:
    for r in csv.DictReader(f):
        L=records[r["record"]]
        a,b=map(exact,(r["low"],r["high"]))
        assert int(r["index"])==len(L) and 0<a<=b<=a+4 and (not L or a>L[-1][1])
        L.append((a,b))
assert sum(map(len,records.values()))==13084

def readings(T,bins):
    # Unknown common offset. Round the midpoint, and certify against both endpoints.
    shift=127*bins+13
    q=[shift+round(Fraction((a+b)*bins,2*N)) for a,b in T]
    assert all(max(abs((v-shift)*N-w*bins) for w in (a,b))<=N for v,(a,b) in zip(q,T))
    d=len(T)*bins
    s=sum(q)
    return [max(-d*2,min(d*2,len(T)*t-s)) for t in q],d

for name,sgn in (("A",-1),("B",1)):
    A=[l//N for l,h in records[name] if l==h and l%N==0]
    T=records["direct"+name]
    assert len(A)==150 and len(T)==2550
    data,d=readings(T,10**6)
    w=d**17
    labels=Counter(round(Fraction(450*mode(x,d)+823*w,2*w)) for x in data)
    assert labels==Counter(A*17)
    data,d=readings(T,10**9)
    w=d**17
    score=Fraction(sum(mode(mode(x,d),w) for x in data),2550*w**17)
    assert sgn*score>0
    print(name,"labels recovered",len(labels),"copies each",min(labels.values()),"measured mean",float(score))
    assert all(mode(-x,d)==-mode(x,d) for x in data)

# Verify direct level signs using the measured integer labels, without using the label order.
for name in ("A","B"):
    T=records["direct"+name]
    counts=Counter()
    for a,b in T:
        lo,hi=sorted((450*mode(a-3*N,N),450*mode(b-3*N,N)))
        t=round(Fraction(lo+hi+2*823*N**17,4*N**17))
        assert lo<(2*t-823)*N**17<hi
        counts[t]+=1
    assert counts==Counter([a//N for a,b in records[name]]*17)
print("Direct root signs confirmed. Rows",sum(map(len,records.values())))

def whole(left,right):
    # Sorted matching minimizes max error in 1D. One offset for the whole list.
    D=[(a-d,b-c) for (a,b),(c,d) in zip(records[left],records[right],strict=True)]
    lower=max(a for a,b in D)-min(b for a,b in D)
    upper=max(b for a,b in D)-min(a for a,b in D)
    assert lower>0 and 0<=upper-lower<=16
    print("All ages",left,right,"threshold times 4N",lower,upper,
          "about",float(Fraction(lower,4*N)))
for a,b in [("A","B"),("level1","level-1"),("directA","directB"),
            ("Pplus","Qminus"),("Pplus","Pminus")]:
    whole(a,b)
