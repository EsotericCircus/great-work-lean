"""Fifteenth rung. Standalone Python 3.12 + SymPy. Run without -O.
A and B denote the 20 integer ages. All root enclosures are rational.
"""
from collections import Counter
from functools import lru_cache
from itertools import combinations, combinations_with_replacement, permutations, product
from math import comb,log2
import csv
import sys
from fractions import Fraction as F
import sympy as s

if not __debug__:
    raise RuntimeError("Enable assertions")
x,y,z=xyz=s.symbols("x y z",real=True)
pos=s.Matrix(xyz)
r2=x*x+y*y+z*z
A=(1,12,25,33,66,85,91,130,132,144,174,213,214,226,238,279,292,303,325,327)
B=tuple(331-v for v in reversed(A))
gap=284058520685355539515392000
P,Q=[s.prod(x+331-2*t for t in seq).expand() for seq in (A,B)]
M=(P+Q)/2
repair=10**43
scale=10**42
C=s.expand(2*s.chebyshevt(13,x/2))
N=10**32
records=[]


def record(family,side,intervals):
    """All enclosures are in centered coordinates except the integer ages."""
    def fmt(v):
        return f"{v//N}.{v%N:032d}"
    for i,(l,h) in enumerate(intervals,1):
        assert 0<=l<=h and h-l<100
        records.append((family,side,i,fmt(l),fmt(h)))


def powers(X,n):
    return [sum(t**i for t in X) for i in range(n+1)]


def newton(poly,n):
    """Power sums of a monic polynomial over the integers or rationals."""
    cs=s.Poly(poly,x).all_coeffs()
    a=[int(v) if v.is_integer else F(int(v.p),int(v.q)) for v in cs]
    d=len(a)-1
    assert a[0]==1
    out=[d]
    for j in range(1,n+1):
        out.append(-sum(a[i]*out[j-i] for i in range(1,min(j-1,d)+1))-(j*a[j] if j<=d else 0))
    return out


def mixture(L,R,order,dimension,alt=None):
    """Compare power sums, omitting the common normalization by dimension."""
    d=dimension
    middle=(L+R)/2
    assert s.degree(L-R,x)==d-order
    u,v,w=[newton(p,2*order) for p in (L,R,middle)]
    assert u[:order]==v[:order] and u[order]!=v[order]
    assert all(u[j]+v[j]==2*w[j] for j in range(2*order))
    assert u[-1]+v[-1]!=2*w[-1]
    if alt is not None:
        other=newton(alt,d)
        assert other[:d]==w[:d] and other[d]!=w[d]
    return F(v[order]-u[order],d), F(u[-1]+v[-1]-2*w[-1],2*d)


def relative(X,m,k,distinct):
    samples=permutations(X,k) if distinct else product(X,repeat=k)
    return Counter(tuple((b-a)%m for b in tail) for a,*tail in samples)


def hist(X,m,t=0):
    return Counter((a+t)%m for a in X)


def accuracy(a,b):
    assert a.total()==b.total()
    n=a.total()
    info=sum(v*log2(2*v/(a[k]+b[k])) for k in a.keys()|b.keys()
             for v in (a[k],b[k]) if v)/(2*n)
    return 1-F((a&b).total(),2*n),info


def align(a,b):
    # Difference histogram with matching multiplicities, no wrapping.
    h=Counter()
    for u in a:
        for v in b:
            h[u-v]+=min(a[u],b[v])
    return max(h.values())


def integer_road():
    print("Integer ages",A,B)
    for side,seq in (("A",A),("B",B)):
        record("Integer20",side,[(t*N,t*N) for t in seq])
    assert powers(A,12)==powers(B,12)
    a,b=[powers(seq,13)[13] for seq in (A,B)]
    assert b-a==gap
    print("Raw 13 sums",a,b,"half-gap ppm",gap*1e6/(a+b))
    assert gap*10**6<a+b
    assert Q==P.subs(x,-x)
    assert align(Counter(A),Counter(B))==12
    assert list((Counter(A)&Counter(v-27 for v in B)).elements())==[1,12,25,66,91,130,174,213,238,279,292,303]
    assert mixture(P,Q,13,20,M+repair)[0]==F(gap*2**13,20)
    assert s.Poly(M,x).count_roots(-s.oo,s.oo)==12 and s.Poly(M,x).sqf_part().degree()==20
    assert s.Poly(M,x).count_roots(-331,331)==12
    assert s.Poly(M+repair,x).count_roots(-331,331)==20
    print("Degree 20 midpoint real roots 12. Repaired 20 real roots, agreement to 19.")
    for seq in (A,B):
        assert sum((2*a-b-c)**13 for a,b,c in product(seq,repeat=3))*2**13==8190*20**2*sum((2*t-331)**13 for t in seq)
    print("Triple contrast",8190*gap//20)
    for m in (7,9,19,23):
        assert hist(A,m)==hist(B,m)
    for m,expected in [(63,12),(90,12),(119,13),(341,12),(437,12)]:
        a,b=hist(A,m),hist(B,m)
        ovs=[(a&hist(B,m,t)).total() for t in range(m)]
        assert max(ovs)==expected
        assert relative(A,m,2,True)==relative(B,m,2,True)
        assert relative(A,m,2,False)==relative(B,m,2,False)
        scores=[accuracy(relative(A,m,3,d),relative(B,m,3,d)) for d in (False,True)]
        print("Clock",m,"calibrated",accuracy(a,b),"triple replacement, distinct",scores,"B",expected)
        if m==437:
            assert scores[0][0]==F(631,800) and scores[1][0]==F(191,228)
            assert not a&b and ovs[410]==12
            assert [(relative(X,m,3,True)[1,13],relative(X,m,3,True)[12,13]) for X in (A,B)]==[(1,0),(0,1)]
            shifted=hist(B,m,410)
            common=a&shifted
            for e in range(5):
                h=common+Counter(sorted((a-common).elements())[:e])+Counter(sorted((shifted-common).elements())[:e])
                assert h.total()==12+2*e and (h-a).total()==(h-shifted).total()==e
            print("Ambiguous full record with four substitutions",sorted(h.elements()))


def boxes(poly):
    """Centered roots enclosed by multiples of 1/N, strictly inside (-2,2)."""
    b=[]
    for (lo,hi),mult in s.intervals(poly,eps=s.Rational(1,N*10)):
        assert mult==1 and -2<lo<=hi<2
        b.append((int(s.floor(N*lo)),int(s.ceiling(N*hi))))
    assert len(b)==13
    return b


def reversed_boxes(levels):
    """Solve (M(y)+repair)/scale = h for each h in levels.
    Compute enclosures of y/200 by certified sign changes on 20 branches.
    """
    piv=[49,82,117,145,194,240,270,301,322,331]
    edges=[-t for t in reversed(piv)]+[0]+piv
    coeff=[int(v) for v in s.Poly(M+repair,x).all_coeffs()]
    signs=[(M+repair).subs(x,t) for t in edges]
    assert all(v*(-1)**i>2*scale for i,v in enumerate(signs))
    # Horner evaluation of N^20 * (M(200*j/N)+repair).
    co=[v*N**i for i,v in enumerate(coeff)]
    def value(j):
        u=200*j
        ans=co[0]
        for v in co[1:]:
            ans=ans*u+v
        return ans
    out=[]
    for i,(a,b) in enumerate(zip(edges,edges[1:])):
        sign=1 if i%2 else -1
        def bracket(target):
            low,high=a*N//200,b*N//200
            goal=target*scale*N**19
            assert sign*(value(low)-goal)<0<sign*(value(high)-goal)
            while high-low>1:
                mid=(low+high)//2
                if sign*(value(mid)-goal)<0:
                    low=mid
                else:
                    high=mid
            return low,high
        for u,v in levels:
            l1,r1=bracket(u)
            l2,r2=bracket(v)
            out.append((min(l1,l2),max(r1,r2)))
    return sorted(out)


def validate(X):
    assert all(-2*N<l<=r<2*N for l,r in X)
    assert all(a[1]<b[0] for a,b in zip(X,X[1:]))


def jitter(L,R=None):
    mirror=R is None
    ranges=[]
    if mirror:
        for i,j in combinations_with_replacement(range(len(L)),2):
            ranges.append((L[i][0]+L[j][0],L[i][1]+L[j][1],i,j))
    else:
        for i,(a,b) in enumerate(L):
            for j,(c,d) in enumerate(R):
                ranges.append((a-d,b-c,i,j))
    ranges.sort()
    assert all(lo>0 or hi<0 for lo,hi,i,j in ranges)
    assert ranges[-1][1]-ranges[0][0]<8*N
    gaps=sorted((b[0]-a[1],b[1]-a[0],a[2:],b[2:]) for a,b in zip(ranges,ranges[1:]))
    lo,hi,I,J=gaps[0]
    assert lo>0 and hi-lo<100
    print("Separated intervals",len(ranges),"jitter bracket",float(F(lo,4*N)),float(F(hi,4*N)),"closest",I,J)
    # For a mirror triple the closest two unordered pairs can supply
    # three disjoint matches. Otherwise check two distinct cross matches.
    if mirror:
        assert len(set(I+J))==4
    else:
        assert I[0]!=J[0] and I[1]!=J[1]
    return lo,hi


def rounded(label,X,Y):
    for side,Z in zip(("A","B") if label=="direct260" else ("plus","minus"), (X,Y)):
        record(label,side,[(3*N+lo,3*N+hi) for lo,hi in Z])
    print(label,"bins / calibrated overlap / maximum overlap")
    for q in [1,2,4,8,16,32,64,128,256,512,1024,4096,65536,10**6,10**7,10**8,10**9,10**10,10**11,10**12]:
        def quantize(Z):
            h=Counter()
            for a,b in Z:
                t=(q*a+N//2)//N
                assert t*N-N//2 < q*a <= q*b < t*N+N//2
                h[t]+=1
            return h
        a,b=quantize(X),quantize(Y)
        overlap=align(a,b)
        print(label,q,(a&b).total(),overlap)


def continuous_and_nested():
    assert C==x**13-13*x**11+65*x**9-156*x**7+182*x**5-91*x**3+13*x
    assert mixture(C+1,C-1,13,13)==(2,1)
    assert newton((C+1).subs(x,x-3),13)[-1]==13*(212601015-1)
    assert newton((C-1).subs(x,x-3),13)[-1]==13*(212601015+1)
    plus,minus,zero=[boxes(C-k) for k in (1,-1,0)]
    for X in (plus,minus,zero):
        validate(X)
    print("13: 13 real roots per level. Pure gap 2. Mixture gap at 26 = 1.")
    jitter(plus)
    rounded("real13",plus,minus)
    # Direct nesting: physical ages y=3+x, C(x)=(t-165.5)/100.
    # Use y-3=x for all moments and phase differences.
    L=sorted(box for t in A for box in boxes(200*C-(2*t-331)))
    R=[(-b,-a) for a,b in reversed(L)]
    assert len(L)==260
    validate(L); validate(R)
    def compose(p):
        return s.Poly(p,x).compose(s.Poly(200*C,x)).monic().as_expr()
    p,q=compose(P),compose(Q)
    delta,_=mixture(p,q,169,260,compose(M+repair))
    assert delta==F(gap,20*100**13)
    print("Direct nesting 260 ages. Gap at 169",delta,float(delta))
    print("Direct formal midpoint real roots 12*13=156; repaired 260 agree to 259.")
    jitter(L)
    rounded("direct260",L,R)
    # Companion experiment: the repaired even polynomial is shared by
    # both sides as the inner map. This changes the construction.
    L,R,T=[reversed_boxes(levels) for levels in (plus,minus,zero)]
    for X in (L,R,T):
        assert len(X)==260
        validate(X)
    # Monic polynomial in y=200*x. Vertical constant changes only.
    inner=s.Poly(M+repair,x)
    outer=s.Poly(sum(int(c)*x**(13-i)*scale**i for i,c in enumerate(s.Poly(C,x).all_coeffs())),x)
    rr=outer.compose(inner).as_expr()
    dl,ex=mixture(rr+scale**13,rr-scale**13,260,260)
    assert dl==2*scale**13 and ex==scale**26
    print("Repaired shared inner. Centered x gap at 260",float(dl/200**260),"mixture gap at 520",float(ex/200**520))
    jitter(L,R)
    rounded("even260",L,R)


def successors():
    a=Counter(A)+Counter(v+24 for v in B)
    b=Counter(B)+Counter(v+24 for v in A)
    U,V=sorted((a-b).elements()),sorted((b-a).elements())
    assert len(U)==len(set(U))==len(V)==len(set(V))==32
    assert all(X==[355-v for v in reversed(X)] for X in (U,V))
    assert powers(U,13)==powers(V,13)
    assert powers(U,14)[14]-powers(V,14)[14]==14*24*gap
    print("Next integer pair",U,V,"gap",14*24*gap)
    f=s.expand(2*s.chebyshevt(14,x/2))
    for sign in (1,-1):
        assert s.Poly(f+sign,x).count_roots(-2,2)==14
    assert mixture(f+1,f-1,14,14)==(2,1)
    print("Next continuous gap 28")


def ray():
    b=s.Symbol("b",positive=True)
    r=s.sqrt(x*x+b*b)
    g=(3003*z-6006*z**3+9009*z**5-8580*z**7+5005*z**9-1638*z**11+231*z**13)/1024
    assert s.simplify((r**13).diff(x,13)/6227020800-g.subs(z,x/r))==0
    assert s.expand(g.diff(z)-3003*(1-z*z)**6/1024)==0
    print("Half-speed ray",g.subs(z,s.Rational(1,2)))


def deriv(p,i):
    # All fields below are polynomials times exp(-r^2/2).
    return (p.diff(xyz[i])-xyz[i]*p).expand()


def curl(v):
    return s.Matrix([deriv(v[(i+2)%3],(i+1)%3)-deriv(v[(i+1)%3],(i+2)%3)
                     for i in range(3)])


def integrate(p):
    # Cartesian integral against exp(-r^2), divided by pi^(3/2).
    return sum(a*s.prod(s.factorial2(k-1)/2**(k//2) for k in powers)
               for powers,a in s.Poly(p.expand(),*xyz).terms()
               if all(k%2==0 for k in powers))


@lru_cache(None)
def weight(powers, radial):
    # Integral over R^3 of x^a y^b z^c r^radial exp(-r^2).
    if any(k%2 for k in powers):
        return s.S.Zero
    base = s.Rational(sum(powers)+3,2)
    return (s.prod(s.gamma(s.Rational(k+1,2)) for k in powers) *
            s.gamma(base+s.Rational(radial,2))/s.gamma(base))


def integral(p, radial=0):
    return s.simplify(sum(a*weight(powers,radial)
                          for powers,a in s.Poly(p.expand(),*xyz).terms()))


def field(label,e,b):
    # Independent of the moment recursion. c = epsilon_0 = 1.
    for vec in (e,b):
        assert sum(deriv(vec[i],i) for i in range(3)).expand()==0
    fields = [(e,b)]
    for _ in range(13):
        E,B0 = fields[-1]
        fields.append((curl(B0),-curl(E)))

    def derivative(k,radial=False):
        def product(v,w):
            return pos.dot(v)*pos.dot(w) if radial else v.dot(w)/2
        return sum(comb(k,j)*sum(product(v,w) for v,w in
                   zip(fields[j],fields[k-j])) for j in range(k+1))

    # Odd radial weights need the spherical gamma integrator.

    U = integrate(derivative(0))*s.pi**s.Rational(3,2)
    F = integral(pos.dot(e.cross(b)),-1)
    raw = integral(derivative(13),13)/6227020800
    terms = [integral(derivative(j,True),j-2)/d for j,d in [(1,2),(3,8),(5,144),(7,5760),(9,403200),(11,43545600)]]
    assert U>0 and abs(F)<=U and raw+sum(terms)==F
    print(label,"raw, six corrections and F in units of pi:",
          [s.simplify(z/s.pi) for z in (raw,*terms,F)])
    return raw,*terms,F


if __name__=="__main__":
    print("SymPy",s.__version__)
    integer_road()
    continuous_and_nested()
    successors()
    ray()
    v = s.Matrix([-y,x,0])
    out = field("Outward",v,curl(r2*v))
    inc = field("Reversed",v,-curl(r2*v))
    assert out[-1]>0 and all(a==-b for a,b in zip(out,inc))
    assert field("Pure electric",v,s.zeros(3,1))==(0,0,0,0,0,0,0,0)
    assert field("Balanced",v,curl(v))[-1]==0


    assert len(records)==1106
    if "--ages" in sys.argv:
        # Explicit optional export to the current directory. Never overwrite an existing file.
        with open("Fifteenth-Ages.csv","x",encoding="utf8",newline="") as out_file:
            writer=csv.writer(out_file)
            writer.writerow(["family","side","age_rank","lower_ticks","upper_ticks"])
            writer.writerows(records)
    print("All tests passed")
