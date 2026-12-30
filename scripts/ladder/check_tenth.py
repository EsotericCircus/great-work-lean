"""Run with Python 3 and SymPy. No input data or network required."""
from itertools import combinations_with_replacement
from collections import Counter
from math import comb, prod, factorial
import sympy as s

if not __debug__:
    raise RuntimeError("Please enable assertions (remove -O)")
x, y, z = xyz = s.symbols("x y z", real=True)
r2 = x*x + y*y + z*z
pos = s.Matrix(xyz)
A = (2,3,12,21,31,40,49,50)
B = (1,5,10,24,28,42,47,51)
KA,KB = 1493049600,282240000
H = y**4-1326*y**3+553809*y**2-72754084*y


def powers(seq,n):
    return [sum(t**i for t in seq) for i in range(1,n+1)]


def histories():
    a,b = powers(A,8),powers(B,8)
    gap = b[-1]-a[-1]
    assert a[:-1]==b[:-1] and gap==9686476800
    print("Raw sums",a,b)
    factors = (1,2,3,5,7,8,11,13)
    difference = sum(z**t for t in B)-sum(z**t for t in A)
    assert s.expand(difference-z*s.prod(1-z**d for d in factors))==0
    assert gap==factorial(8)*prod(factors)
    print("Factors",factors,"product",prod(factors))
    mid = 8*x**8+74256*x**6+91092120*x**4+19414305456*x**2+384568196676
    for seq,k,delta in ((A,KA,-gap//2),(B,KB,gap//2)):
        xs = [v-26 for v in seq]
        assert s.expand(s.prod(x-v for v in xs)-H.subs(y,x*x)-k)==0
        assert powers(xs,8)==[0,2652,0,1301316,0,693368052,0,391669355076-8*k]
        assert all(-H.subs(y,v*v)==k for v in xs)
        assert s.expand(sum((x+v)**8 for v in xs)-mid-delta)==0
        print("Centered sums",powers(xs,8),"K",k)
    assert mid.subs(x,57)<gap//2*10**6<mid.subs(x,58)
    print("1 ppm crossover",s.nsolve(mid-gap//2*10**6,x,58,prec=50)-26)
    # Isolate each critical point with rational endpoints. Bound H by
    # interval arithmetic on each monomial to certify the ordering.
    boxes = s.intervals(H.diff(y),eps=s.Rational(1,10**22))
    values = []
    for (lo,hi),mult in boxes:
        assert mult==1 and 0<lo<hi<676
        l = lo**4-1326*hi**3+553809*lo**2-72754084*hi
        h = hi**4-1326*lo**3+553809*hi**2-72754084*lo
        assert h-l<s.Rational(1,10**10)
        values.append((l,h))
        print("Critical y, H",s.N(lo,17),s.N(l,17))
    assert len(boxes)==3 and values[0][1]<values[2][0]<values[2][1]<0<values[1][0]
    assert H.subs(y,676)>0
    matches = [w for w in combinations_with_replacement(range(26),4)
               if sum(v*v for v in w)==1326 and sum(v**4 for v in w)==650658
               and sum(v**6 for v in w)==346684026]
    print("All integral magnitude tuples",matches)
    assert matches==[(2,16,21,25),(5,14,23,24)]
    # Traces of powers of a companion matrix give power sums of roots.
    def means(k):
        mat = s.zeros(8)
        for i in range(7):
            mat[i+1,i] = 1
        mat[:,7] = s.Matrix([-k,0,72754084,0,-553809,0,1326,0])
        return [(mat**j).trace()/8 for j in range(1,17)]
    ma,mb,mc = map(means,(KA,KB,(KA+KB)//2))
    assert ma==[s.Rational(v,8) for v in powers([t-26 for t in A],16)]
    assert mb==[s.Rational(v,8) for v in powers([t-26 for t in B],16)]
    gaps = [(a+b)/2-c for a,b,c in zip(ma,mb,mc)]
    print("Blend minus midpoint",gaps)
    assert gaps==[0]*15+[((KA-KB)//2)**2]
    C = (2,18,42,66,113,116,169,175,199)
    D = tuple(200-t for t in reversed(C))
    print("Next histories",C,D)
    dc = [a-b for a,b in zip(powers(C,9),powers(D,9))]
    print("Next differences",dc)
    assert dc==[0]*8+[30396825300441600]


def receiver():
    def hist(seq,m,shift=0):
        return Counter((a+shift)%m for a in seq)
    blind = [m for m in range(1,52) if hist(A,m)==hist(B,m)]
    print("Blind periods",blind)
    assert blind==[1,2,3,4,5,7,8,11,13]
    assert min(m for m in range(1,52) if not hist(A,m)&hist(B,m))==14
    for m in (2,7,14):
        print("Period",m,sorted(hist(A,m).items()),sorted(hist(B,m).items()))
    def paired(seq,shift=0):
        return Counter(((a+shift)%2,(a+shift)%7) for a in seq)
    def unpaired(seq):
        return Counter((a%2,b%7) for a in seq for b in seq)
    assert not paired(A)&paired(B) and unpaired(A)==unpaired(B)
    assert paired(A,7)==paired(B) and paired(B,7)==paired(A)
    for seq in (A,B):
        for t in seq:
            assert ((t%2==1)==(t%7 in (0,3)))==(seq==A)
    # Two possible unknown global offsets have the same mixture law.
    assert paired(A)+paired(A,7)==paired(B)+paired(B,7)
    print("Decoder, swapping, independent draws and random offsets passed")


def D(p,i):
    # All fields below are polynomials times exp(-r^2/2).
    return (p.diff(xyz[i])-xyz[i]*p).expand()


def curl(v):
    return s.Matrix([D(v[(i+2)%3],(i+1)%3)-D(v[(i+1)%3],(i+2)%3)
                     for i in range(3)])


def integrate(p):
    # Cartesian integral against exp(-r^2), divided by pi^(3/2).
    return sum(a*s.prod(s.factorial2(k-1)/2**(k//2) for k in powers)
               for powers,a in s.Poly(p.expand(),*xyz).terms()
               if all(k%2==0 for k in powers))


def field(label,e,b):
    for v in (e,b):
        assert sum(D(v[i],i) for i in range(3)).expand()==0
    fields = [(e,b)]
    for _ in range(8):
        E,H = fields[-1]
        fields.append((curl(H),-curl(E)))

    def derivative(k,radial=False):
        def product(v,w):
            return pos.dot(v)*pos.dot(w) if radial else v.dot(w)/2
        return sum(comb(k,j)*sum(product(v,w) for v,w in
                   zip(fields[j],fields[k-j])) for j in range(k+1))

    U = integrate(derivative(0))
    raw = integrate(r2**4*derivative(8))/(40320*U)
    term2 = integrate(derivative(2,True))/(3*U)
    term4 = integrate(r2*derivative(4,True))/(30*U)
    term6 = integrate(r2**2*derivative(6,True))/(840*U)
    total = raw+term2+term4+term6
    assert U>0 and total==1
    print(label,"raw, R2, R4, R6, total",raw,term2,term4,term6,total)
    return raw,term2,term4,term6


if __name__=="__main__":
    print("SymPy",s.__version__)
    histories()
    receiver()
    b,c,t = s.symbols("b c t", real=True)
    assert s.diff((b**2+c**2*(t+x)**2)**4,t,8)==40320*c**8
    v = s.Matrix([-y,x,0])
    zero = s.zeros(3,1)
    field("swirl",v,zero)
    field("z times swirl",z*v,zero)
    field("curl of swirl",curl(v),zero)
    out = field("outward",v,curl(r2*v))
    inc = field("reversed",v,-curl(r2*v))
    assert out==inc
    print("All checks passed")
