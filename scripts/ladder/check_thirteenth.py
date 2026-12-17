"""Thirteenth rung. Python 3.12 and SymPy. No external data files."""
from functools import lru_cache
from collections import Counter
from itertools import combinations,product
from math import comb,lcm,log2
import sympy as s
G=(6,7,134,183,203,243,328,416,417,494,616,621,622,704,817,829)
J=tuple(830-a for a in reversed(G))
from itertools import permutations,combinations_with_replacement
x=s.Symbol('x')
def hist(X,m): return Counter(v%m for v in X)
def rel(X,m,k,distinct=False):
    draws=permutations(X,k) if distinct else product(X,repeat=k)
    return Counter(tuple((b-a)%m for b in bs) for a,*bs in draws)
def stats(a,b):
    assert a.total()==b.total()
    n=a.total()
    err=s.Rational((a&b).total(),2*n)
    info=sum(v*log2(2*v/(a[k]+b[k])) for k in a.keys()|b.keys()
             for v in [a[k],b[k]] if v)/(2*n)
    return 1-err,info

if not __debug__:
    raise RuntimeError("Run without -O so assertions are active")
x,y,z=xyz=s.symbols("x y z",real=True)
pos=s.Matrix(xyz)
r2=x*x+y*y+z*z
gap=126371199474169962504192000


def powers(seq,n):
    return [sum(v**j for v in seq) for j in range(n+1)]


def root_sums(poly,n):
    # Newton sums for a monic polynomial, including the root count at j=0.
    a=s.Poly(poly,x).all_coeffs()
    assert a[0]==1
    d=len(a)-1
    p=[d]
    for j in range(1,n+1):
        p.append(-sum(a[i]*p[j-i] for i in range(1,min(d,j-1)+1))
                 -(j*a[j] if j<=d else 0))
    return p


def max_match(A,B,m):
    a=hist(A,m)
    overlaps=[(a&hist([v+j for v in B],m)).total() for j in range(m)]
    return max(overlaps),[j for j,v in enumerate(overlaps) if v==max(overlaps)]


def next_accuracy(m):
    return stats(hist(G,m),hist(J,m))[0]


def integer_road():
    print("Integer road",G,J)
    p,q=[powers(X,11) for X in (G,J)]
    assert p[:11]==q[:11] and p[11]-q[11]==gap
    a,b=[[v-415 for v in seq] for seq in (G,J)]
    print("Centered sums G",powers(a,11))
    assert s.expand(sum((x+t)**11 for t in a)-sum((x+t)**11 for t in b))==gap
    assert gap*10**6<p[11]+q[11]
    print("Half-gap ppm at t=0",gap*10**6/(p[11]+q[11]))
    for X in (G,J):
        total=sum((2*u-v-w)**11 for u,v,w in product(X,repeat=3))
        assert total==16**2*2046*sum((t-415)**11 for t in X)
    print("Unwrapped triple moment difference",2046*gap//16)
    # A degree-16 monic polynomial is fixed by the first 16 power sums.
    P,Q=[s.prod(x-v for v in seq).expand() for seq in (a,b)]
    M=(P+Q)/2
    blend=[s.Rational(u+v,2) for u,v in zip(powers(a,22),powers(b,22))]
    assert s.degree(P-Q,x)==5 and root_sums(M,21)==blend[:22]
    assert root_sums(M,22)[22]!=blend[22]
    constant=M.subs(x,0)
    assert M.subs(x,-x)==M and constant==-2247896357112596853504847504195584
    assert s.Poly(M,x).count_roots(-s.oo,s.oo)==14
    alt=M-constant+10**33
    assert s.Poly(alt,x).count_roots(-415,415)==16
    assert root_sums(alt,15)==blend[:16] and root_sums(alt,16)[16]!=blend[16]
    print("Midpoint constant",constant,"real roots 14. Positive constant replacement has 16 real roots and matches through 15.")
    for m in (7,8,9,10):
        assert hist(G,m)==hist(J,m)
    for m,score,k in [(14,s.Rational(3,4),16),(63,s.Rational(15,16),8),(72,1,9),(90,1,6)]:
        a0,b0=hist(G,m),hist(J,m)
        assert next_accuracy(m)==score and rel(G,m,2)==rel(J,m,2)
        bound,shifts=max_match(G,J,m)
        assert bound==k
        print("Cycle",m,"calibrated",stats(a0,b0),"overlap",bound,shifts)
        for distinct in (False,True):
            A,B=rel(G,m,3,distinct),rel(J,m,3,distinct)
            print("Triple distinct",distinct,"accuracy, bits",stats(A,B))
            if m==63:
                assert stats(A,B)[0]==(s.Rational(99,140) if distinct else s.Rational(343,512))
                assert [(A[t],B[t]) for t in [(1,2),(1,4),(3,4),(5,8),(3,8)]]==[(3,3),(5,2),(2,5),(3,0),(0,3)]
        if m==14:
            assert hist([t+7 for t in J],14)==hist(G,14)
        # Exhibit ambiguous subsets with e errors at k=B+2e, even with duplicates.
        u=hist([t+shifts[-1] for t in J],m)
        common=a0&u
        for e in range((16-k)//2+1):
            observed=common+Counter(sorted((a0-common).elements())[:e])+Counter(sorted((u-common).elements())[:e])
            assert observed.total()==k+2*e and (observed-u).total()==(observed-a0).total()==e
        print("Largest ambiguous record",sorted(observed.elements()))
    assert (hist(G,63)&hist(J,63))==Counter([13,61])
    assert max(Counter(a-b for a,b in product(G,J)).values())==6
    assert min(m for m in range(1,64) if next_accuracy(m)==1)==44


def real_road():
    f=s.expand(2*s.chebyshevt(11,x/2))
    assert f==x**11-11*x**9+44*x**7-77*x**5+55*x**3-11*x
    assert all(s.Poly(f-k,x).count_roots(-2,2)==11 for k in (-1,0,1))
    for k in (-1,1):
        raw=root_sums(f.subs(x,x-3)-k,11)
        assert raw[-1]==101618253+11*k
        print("Real raw sums",raw)
        # Independent companion-matrix calculation in the centered coordinate.
        mat=s.zeros(11)
        for j in range(10):
            mat[j+1,j]=1
        mat[:,10]=s.Matrix([k,11,0,-55,0,77,0,-44,0,11,0])
        assert mat.charpoly().all_coeffs()==s.Poly(f-k,x).all_coeffs()
        assert root_sums(f-k,22)==[(mat**j).trace() for j in range(23)]
    plus,minus,mid=[root_sums(f-k,22) for k in (1,-1,0)]
    assert plus[:11]==minus[:11] and plus[11]==11 and minus[11]==-11
    assert [(a+b)/2-c for a,b,c in zip(plus,minus,mid)]==[0]*22+[11]
    assert 11*10**6<101618253
    print("Real half-gap ppm",11*10**6/101618253,"mixture normalized gap at order 22 = 1")
    # Certified rational intervals for the 11 ages, including the root 4.
    boxes=[(lo+3,hi+3) for (lo,hi),mult in s.intervals(f-1,eps=s.Rational(1,10**28)) if mult==1]
    assert len(boxes)==11
    sums=sorted((a+c,b+d,i,j) for (i,(a,b)),(j,(c,d)) in combinations_with_replacement(enumerate(boxes),2))
    assert len(sums)==66 and sums[-1][1]-sums[0][0]<8
    ds=[(r[0]-l[1],r[1]-l[0],l[2:],r[2:]) for l,r in zip(sums,sums[1:])]
    lo,hi,i,j=min(ds)
    assert lo>0 and hi-lo<s.Rational(1,10**25)
    assert (i,j)==((4,9),(6,6)) and sorted(ds)[1][0]>hi
    assert all(not (l<=6<=h) for l,h,_,_ in sums)
    print("Ages plus",[float((a+b)/2) for a,b in boxes])
    print("Closest pair sums",i,j,"delta",lo.evalf(19),hi.evalf(19),"jitter threshold", (lo/4).evalf(17))
    # Unique unordered pair sums imply unique ordered nonzero differences.
    # A triple with 3 distinct identities determines the mirror side.
    repeat=11**3-11*10*9
    print("Accuracy for exact triples with replacement",1-s.Rational(repeat,2*11**3))
    assert 1-s.Rational(repeat,2*11**3)==s.Rational(211,242)
    for scale in [1,2,3,4,10,16,64,128,512]:
        A=[]
        for lo,hi in boxes:
            index=s.floor(scale*lo+s.Rational(1,2))
            assert index==s.floor(scale*hi+s.Rational(1,2))
            assert scale*lo>index-s.Rational(1,2) and scale*hi<index+s.Rational(1,2)
            A.append(int(index))
        B=[6*scale-t for t in reversed(A)]
        score=stats(Counter(A),Counter(B))[0]
        # With period 63 and span under 4, one shift cannot wrap differences.
        bound=max((Counter(A)&Counter(v+t for v in B)).total() for t in {a-b for a in A for b in B})
        print("Subdivisions",scale,"calibrated",score,"unknown integer-bin shift overlap",bound)
        if scale==1:
            assert score==s.Rational(6,11) and bound==10
        if scale==2:
            assert A==B==[2,2,3,4,5,6,7,8,9,10,10]
        if scale==16:
            assert score==1 and bound==6
        if scale==512:
            assert bound==2


def successors():
    U=(1,12,25,66,91,130,174,213,238,279,292,303)
    V=(4,6,31,58,105,117,187,199,246,273,298,300)
    a,b=powers(U,12),powers(V,12)
    assert a[:12]==b[:12] and a[-1]-b[-1]==809283534716112648192000
    g=s.expand(2*s.chebyshevt(12,x/2))
    assert all(s.Poly(g-k,x).count_roots(-2,2)==12 for k in (-1,1))
    u,v=[root_sums(g.subs(x,x-3)-k,12) for k in (1,-1)]
    assert u[:12]==v[:12] and u[12]-v[12]==24
    print("Next twelfth gaps",a[-1]-b[-1],u[12]-v[12])


def ray():
    b=s.Symbol("b",positive=True)
    r=s.sqrt(x*x+b*b)
    g=(693*z-1155*z**3+1386*z**5-990*z**7+385*z**9-63*z**11)/256
    assert s.simplify((r**11).diff(x,11)/39916800-g.subs(z,x/r))==0
    assert s.expand(g.diff(z)-693*(1-z*z)**5/256)==0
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
    for _ in range(11):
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
    raw = integral(derivative(11),11)/39916800
    terms = [integral(derivative(j,True),j-2)/d for j,d in [(1,2),(3,8),(5,144),(7,5760),(9,403200)]]
    assert U>0 and abs(F)<=U and raw+sum(terms)==F
    print(label,"raw, five corrections and F in units of pi:",
          [s.simplify(z/s.pi) for z in (raw,*terms,F)])
    return raw,*terms,F


if __name__=="__main__":
    print("SymPy",s.__version__)
    integer_road()
    real_road()
    successors()
    ray()
    v = s.Matrix([-y,x,0])
    out = field("Outward",v,curl(r2*v))
    inc = field("Reversed",v,-curl(r2*v))
    assert out[-1]>0 and all(a==-b for a,b in zip(out,inc))
    assert field("Pure electric",v,s.zeros(3,1))==(0,0,0,0,0,0,0)
    assert field("Balanced",v,curl(v))[-1]==0


    print("All tests passed")
