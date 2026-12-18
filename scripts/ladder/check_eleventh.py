"""Standalone exact and numerical tests for the ninth spatial moment."""
from functools import lru_cache
from math import log2
from collections import Counter
from itertools import combinations, product
from math import comb, lcm
import sympy as s
C=(2,18,42,66,113,116,169,175,199)
D=tuple(200-t for t in reversed(C))
x=s.Symbol('x')
q=[t-100 for t in C]
def hist(X,m): return Counter(v%m for v in X)
def blind(m):return hist(C,m)==hist(D,m)
def perfect(m):return not hist(C,m)&hist(D,m)

if not __debug__:
    raise RuntimeError("Remove -O to keep checks enabled")
x,y,z = xyz = s.symbols('x y z',real=True)
r2 = x*x+y*y+z*z
pos = s.Matrix(xyz)
K0=1688712516691200
H=x**9-20730*x**7+139725633*x**5-336534863320*x**3+182883894939216*x


def sums(X,n):
    return [sum(a**i for a in X) for i in range(n+1)]


def histories():
    print("SymPy",s.__version__)
    P=9*x**9+1492560*x**7+37870971768*x**5+206376322435920*x**3+192815995859030052*x
    for seq,k in [(C,K0),(D,-K0)]:
        xs=[a-100 for a in seq]
        assert s.expand(s.prod(x-v for v in xs)-H+k)==0
        p=sums(xs,9)
        assert p==[9,0,41460,0,300563268,0,2456860981380,0,21423999539892228,9*k]
        assert s.expand(sum((x+t)**9 for t in xs)-P-9*k)==0
        print(seq,"centered sums",p,"raw ninth",sums(seq,9)[9])
        # Three unwrapped independent timestamps, with replacement
        m=[s.Rational(sum((2*a-b-c)**j for a,b,c in product(seq,repeat=3)),729)
           for j in range(1,10,2)]
        assert m==[0,0,0,0,510*k]
        print("Odd triple moments",m)
    assert sums(C,8)==sums(D,8)
    assert Counter(a-b for a,b in product(C,repeat=2))==Counter(a-b for a,b in product(D,repeat=2))
    print("1 ppm crossover",s.nsolve(P/(9*K0*10**6)-1,x,175,prec=40)-100)
    assert P.subs(x,173)<9*K0*10**6<P.subs(x,174)
    boxes=s.intervals(H.diff(x),eps=s.Rational(1,10**24))
    assert len(boxes)==8
    for (lo,hi),mult in boxes[4:]:
        assert 0<lo<hi<100 and mult==1
        ends=[(coef*lo**j,coef*hi**j) for (j,),coef in s.Poly(H,x).terms()]
        low=sum(min(t) for t in ends)
        high=sum(max(t) for t in ends)
        assert high-low<s.Rational(1,10000)
        assert (17*10**14<low<high<18*10**14 if hi<20 else
                high < -18*10**14 if hi<50 or lo>90 else low>18*10**14)
        print("Extremum",lo.evalf(16),low.evalf(20))
    assert K0<17*10**14<18*10**14<H.subs(x,100)
    keys=Counter(int(H.subs(x,v)) for v in range(-99,100))
    assert sorted(k for k,n in keys.items() if n==9)==[-K0,K0]
    # No integral critical points, so integer roots cannot repeat.
    assert not s.ground_roots(H.diff(x),x)
    K=s.Symbol("K")
    mat=s.zeros(9)
    for i in range(8):
        mat[i+1,i]=1
    mat[:,8]=s.Matrix([K,-182883894939216,0,336534863320,0,-139725633,0,20730,0])
    assert mat.charpoly().all_coeffs()==s.Poly(H-K,x).all_coeffs()
    for j in range(19):
        m=s.expand((mat**j).trace()/9)
        for sign in (1,-1):
            assert 9*m.subs(K,sign*K0)==sum((sign*t)**j for t in q)
        assert (m.diff(K,2)==(0 if j<18 else 2))
    print("Blend gap at order 18",K0**2)
    E,F=[sorted(314+d*t for d in (-1,1) for t in seq)
         for seq in [(71,131,308,180,307),(99,100,301,188,313)]]
    assert sums(E,9)==sums(F,9)
    assert sums(F,10)[10]-sums(E,10)[10]==56872727036080091136000
    print("Next histories",E,F)


def stats(a,b):
    assert a.total()==b.total()
    n=a.total()
    err=s.Rational((a&b).total(),2*n)
    info=sum(v*log2(2*v/(a[k]+b[k])) for k in a.keys()|b.keys()
             for v in [a[k],b[k]] if v)/(2*n)
    return 1-err,info


def clocks():
    assert [m for m in range(1,200) if blind(m)]==[1,2,3,4,5,7,9,11,13,17,23,29,41]
    assert min(m for m in range(1,200) if perfect(m))==19
    assert [(a,b) for a,b in combinations(range(2,10),2)
            if blind(a) and blind(b) and perfect(lcm(a,b))]==[(7,9)]
    for m,score,trip,signature in [(14,s.Rational(13,18),s.Rational(97,162),4),
                                   (63,1,s.Rational(343,486),1)]:
        a,b=hist(C,m),hist(D,m)
        print("Period",m,sorted(a.items()),sorted(b.items()),"accuracy and bits",stats(a,b))
        assert stats(a,b)[0]==score
        if m==63:
            assert len(a.keys()|b.keys())==18
        # One common uniformly random phase per observation batch.
        # The first residue is uniform and independent of the differences.
        def relative(X,n):
            return Counter(tuple((v-u)%m for v in tail)
                           for u,*tail in product(X,repeat=n))
        assert relative(C,2)==relative(D,2)
        aa,bb=relative(C,3),relative(D,3)
        print("Three draws without origin, accuracy and bits",stats(aa,bb))
        assert stats(aa,bb)[0]==trip
        for X,sign in [(C,1),(D,-1)]:
            for offset in range(m):
                h=hist([v+offset for v in X],m)
                def count(i):
                    return sum(h[j]*h[(j+i)%m]*h[(j+4)%m] for j in range(m))
                assert count(1)-count(3)==sign*signature
            print("All",m,"offsets checked. T(1,4), T(3,4)",count(1),count(3))
    for X in (C,D):
        assert Counter((a%7,b%9) for a,b in product(X,repeat=2))==Counter(
            (a%7,b%9) for a,b in product(C,repeat=2))


def ray():
    b=s.Symbol("b",positive=True)
    r=s.sqrt(x**2+b**2)
    g=(315*z-420*z**3+378*z**5-180*z**7+35*z**9)/128
    assert s.simplify((r**9).diff(x,9)/362880-g.subs(z,x/r))==0
    assert s.expand(g.diff(z)-315*(1-z*z)**4/128)==0
    print("Ray at half radial speed",g.subs(z,s.Rational(1,2)))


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
    for _ in range(9):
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
    raw = integral(derivative(9),9)/362880
    terms = [integral(derivative(j,True),j-2)/d for j,d in [(1,2),(3,8),(5,144),(7,5760)]]
    assert U>0 and abs(F)<=U and raw+sum(terms)==F
    print(label,"raw, four corrections and F in units of pi:",
          [s.simplify(z/s.pi) for z in (raw,*terms,F)])
    return raw,*terms,F


if __name__=="__main__":
    histories()
    clocks()
    ray()
    v = s.Matrix([-y,x,0])
    out = field("Outward",v,curl(r2*v))
    inc = field("Reversed",v,-curl(r2*v))
    assert out[-1]>0 and all(a==-b for a,b in zip(out,inc))
    assert field("Pure electric",v,s.zeros(3,1))==(0,0,0,0,0,0)
    assert field("Balanced",v,curl(v))[-1]==0


    print("All tests passed")
