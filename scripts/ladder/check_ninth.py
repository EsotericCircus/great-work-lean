"""Seventh moments. Run Python 3 with SymPy, with assertions enabled.
Direct field checks reuse the Gaussian integrator from check_eighth.py.
"""
from math import comb
import sympy as s
from check_eighth import D, curl, integrate, pos, r2, x, y, xyz

A = (1,19,28,59,65,90,102)
B = (2,14,39,45,76,85,103)
K0 = 6983776800
H = x**7-4214*x**5+4716649*x**3-1218798036*x


def sums(xs,n):
    return tuple(sum(t**k for t in xs) for k in range(n+1))


def histories():
    assert B == tuple(104-t for t in reversed(A))
    baseline = 7*x**7+21*8428*x**5+35*16648996*x**3+7*37719739588*x
    profiles = []
    for seq,k in [(A,-K0),(B,K0)]:
        q = [t-52 for t in seq]
        assert s.expand(s.prod(x-v for v in q)-H+k)==0
        assert sums(q,7)==(7,0,8428,0,16648996,0,37719739588,7*k)
        assert s.expand(sum((x+t)**7 for t in q)-baseline-7*k)==0
        print("ages",seq,"raw sums 1-7",sums(seq,7)[1:],"K",k)
        profiles.append(sums(q,14))
    # Statically compare the root power sums of H(x)-K using traces
    # of the multiplication-by-x matrix in the quotient ring.
    K = s.Symbol("K")
    mat = s.zeros(7)
    for i in range(6):
        mat[i+1,i] = 1
    mat[:,6] = s.Matrix([K,1218798036,0,-4716649,0,4214,0])
    assert mat.charpoly().all_coeffs() == s.Poly(H-K,x).all_coeffs()
    powers = [s.trace(mat**j).expand() for j in range(15)]
    for j,v in enumerate(powers):
        assert v.subs(K,-K0)==profiles[0][j] and v.subs(K,K0)==profiles[1][j]
        if j<14:
            assert s.degree(v,K)<=1
            assert 2*v.subs(K,0)==profiles[0][j]+profiles[1][j]
    assert (powers[14]-powers[14].subs(K,0)).expand()==7*K**2
    print("Equal blend vs K=0: normalized gap at order 14 =",K0**2)
    print("K=0 centered polynomial:",s.factor(H))
    critical = sorted(float(v) for v in s.nroots(s.diff(H,x)) if v>0)
    bound = min(abs(float(H.subs(x,t))) for t in critical)
    print("Admissible |K| bound",bound)
    assert K0<bound<float(H.subs(x,52))
    # Exact integer support check. An admissible key must be H(v) for
    # each of seven centered integers v in [-51,51], with multiplicity.
    found = []
    for k in sorted({int(H.subs(x,v)) for v in range(-51,52)}):
        roots = s.polys.polytools.ground_roots(H-k,x)
        xs = sorted(int(r)+52 for r,m in roots.items() if r.is_integer for _ in range(m))
        if len(xs)==7:
            found.append(tuple(xs))
    assert sorted(found)==[A,B]
    print("Integer solutions:",found)
    cut = s.nsolve(baseline/(7*K0*10**6)-1,x,166,prec=35)-52
    print("1 ppm crossover after",cut,"ticks")
    assert baseline.subs(x,165)<7*K0*10**6<baseline.subs(x,166)
    C,D8 = (2,3,12,21,31,40,49,50),(1,5,10,24,28,42,47,51)
    assert sums(C,7)==sums(D8,7)
    gap = sums(D8,8)[8]-sums(C,8)[8]
    assert gap == 9686476800
    print("Eight-packet gap at degree eight:",gap)


def ray():
    t = s.Symbol("t",real=True)
    b = s.Symbol("b",positive=True)
    r = s.sqrt(t*t+b*b)
    v = t/r
    g = (35*v-35*v**3+21*v**5-5*v**7)/16
    assert s.simplify((r**7).diff(t,7)/5040-g)==0
    print("Ray at radial velocity c/2:",s.simplify(g.subs({t:1,b:s.sqrt(3)})))


def field(label,e,b):
    # Independent of the moment recursion. c = epsilon_0 = 1.
    for vec in (e,b):
        assert sum(D(vec[i],i) for i in range(3)).expand()==0
    fields = [(e,b)]
    for _ in range(7):
        E,B0 = fields[-1]
        fields.append((curl(B0),-curl(E)))

    def derivative(k,radial=False):
        def product(v,w):
            return pos.dot(v)*pos.dot(w) if radial else v.dot(w)/2
        return sum(comb(k,j)*sum(product(v,w) for v,w in
                   zip(fields[j],fields[k-j])) for j in range(k+1))

    # Odd radial weights need the spherical gamma integrator.
    from check_seventh import integral
    U = integrate(derivative(0))*s.pi**s.Rational(3,2)
    F = integral(pos.dot(e.cross(b)),-1)
    raw = integral(derivative(7),7)/5040
    terms = [integral(derivative(j,True),j-2)/d for j,d in [(1,2),(3,8),(5,144)]]
    assert U>0 and abs(F)<=U and raw+sum(terms)==F
    print(label,"raw, three corrections and F in units of pi:",
          [s.simplify(z/s.pi) for z in (raw,*terms,F)])
    return raw,*terms,F


if __name__=="__main__":
    histories()
    ray()
    v = s.Matrix([-y,x,0])
    out = field("Outward",v,curl(r2*v))
    inc = field("Reversed",v,-curl(r2*v))
    assert out[-1]>0 and all(a==-b for a,b in zip(out,inc))
    assert field("Pure electric",v,s.zeros(3,1))==(0,0,0,0,0)
    assert field("Balanced",v,curl(v))[-1]==0
