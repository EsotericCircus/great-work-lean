"""Interval check for the 552-tick signed bispectrum on the two 88-event records.
Requires Python 3.12 and mpmath. Run without -O. All timings here are integer bins.
"""
from itertools import combinations,combinations_with_replacement,product
from math import pi,cos
from mpmath import iv

if not __debug__:
    raise RuntimeError("Assertions must be enabled")
iv.dps=28
U=(1,12,30,33,48,50,63,66,76,80,83,85,91,101,130,132,134,137,141,142,144,149,153,159,181,189,195,206,207,211,212,214,223,224,227,231,242,243,245,259,260,264,268,270,279,281,285,289,290,304,306,307,318,322,325,326,335,337,338,342,343,354,360,368,390,396,400,405,407,408,412,415,417,419,448,458,464,466,469,473,483,486,499,501,516,519,537,548)
V=(4,6,36,39,45,49,56,57,74,77,90,105,107,109,110,115,118,120,135,151,157,168,173,176,180,183,185,187,188,198,216,218,230,233,235,237,241,246,250,251,258,262,267,269,280,282,287,291,298,299,303,308,312,314,316,319,331,333,351,361,362,364,366,369,373,376,381,392,398,414,429,431,434,439,440,442,444,459,472,475,492,493,500,504,510,513,543,545)


def choose():
    # Exploratory ranking. Independent rigorous tests use the winning frequencies only.
    def Z(T,k):
        return sum(cos(pi*(2*t-549)*k/552) for t in T)/88
    signals=[]
    for i in range(1,12):
        for j in range(-11,13):
            if j==0:
                continue
            u,v=[Z(T,24*i)*Z(T,23*j)*Z(T,24*i+23*j) for T in (U,V)]
            if u*v<0:
                signals.append((min(abs(u),abs(v)),i,j,u,v))
    print("Numerical screen: margin, i, j, U, V",max(signals))
    assert max(signals)[1:3]==(11,-4)


def cis(theta):
    return iv.mpc(iv.cos(theta),iv.sin(theta))


def coefficient(T,k):
    return sum((cis(iv.pi*(((2*t-549)*k)%1104)/552) for t in T),iv.mpc(0))


def score(T,h,k):
    a,b,c=[coefficient(T,t) for t in (h,k,h+k)]
    return (a*b/c*abs(c)**2).real/88**3


def test(T,sg):
    # Center the record and rotate each coefficient to a positive real number.
    a,b,c=[sign*coefficient(T,k).real for sign,k in [(1,264),(-1,-92),(-sg,172)]]
    assert a>16 and b>6 and c>15
    print("Base",score(T,24,23),"selected",score(T,264,-92))
    # For one reading with normalized first two phasors u,v, the third is sg*u*v.
    vs=[cis(iv.pi*(2*i+1)/6) for i in range(6)]
    buckets=[[] for _ in vs]
    for t in T:
        u=cis(iv.pi*(((2*t-549)*264)%1104)/552)
        k=(277-t)%6
        buckets[k].append((u,sg*u*vs[k]))
    # For |w|<=r<1, |log(1+w)-w| <= -log(1-r)-r.
    def tail(r):
        assert r<1
        return -iv.log(1-r)-r
    def costs(z,y):
        return [abs(1/z-sg*v/y) for v in vs]
    cost=costs(a,c)
    err=tail(6/a)+tail(6/c)
    cases=list(combinations_with_replacement(range(6),3))
    sums={t:sum((vs[v] for v in t),iv.mpc(0)) for t in cases}
    pen={t:sum(cost[v] for v in t) for t in cases}
    split=0
    refined=0
    limit=iv.pi/2
    for ins,outs in product(cases,repeat=2):
        beta=b+sums[ins]-sums[outs]
        if abs(iv.arg(beta))+err+pen[ins]+pen[outs]<limit:
            continue
        split+=1
        groups=[list(combinations(buckets[k],outs.count(k))) for k in set(outs)]
        for block in product(*groups):
            removed=[item for group in block for item in group]
            z=a-sum((p[0] for p in removed),iv.mpc(0))
            y=c-sum((p[1] for p in removed),iv.mpc(0))
            bound=abs(iv.arg(beta*z/y))+tail(3/abs(z))+tail(3/abs(y))
            bound+=sum(abs(1/z-sg*vs[i]/y) for i in ins)
            assert bound<limit,(outs,ins,bound)
            refined+=1
    print("Triplet class pairs",len(cases)**2,"split",split,"refined tests",refined)
    remove,add=(([91,415,1,325],[334,472,106,172]) if sg<0 else
                ([308,398,218,56],[89,89,227,503]))
    Z=[v for v in T if v not in remove]+add
    assert len(Z)==88 and sg*score(Z,264,-92)<0
    print("Four changes flip sign",remove,add,score(Z,264,-92))


if __name__=="__main__":
    choose()
    test(U,-1)
    test(V,1)
    print("Signed receiver passed")
