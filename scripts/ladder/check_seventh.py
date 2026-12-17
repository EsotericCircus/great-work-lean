"""Exact checks. Run python check_seventh.py with SymPy 1.14 or compatible.
The field computation uses curl recurrences, independently of the weighted
stress-tensor recursion. The field units set c = epsilon_0 = 1.
"""
from functools import lru_cache
from math import comb, sqrt
import sympy as s

x,y,z = xyz = s.symbols("x y z", real=True)
r2 = x*x+y*y+z*z
X = s.Matrix(xyz)


def d(p, i):
    # Polynomial times exp(-r^2/2), Gaussian suppressed throughout.
    return (p.diff(xyz[i]) - xyz[i]*p).expand()


def curl(v):
    return s.Matrix([d(v[(i+2)%3],(i+1)%3)-d(v[(i+1)%3],(i+2)%3)
                     for i in range(3)])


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


def check_field(label, e, b):
    for F in (e,b):
        assert sum(d(F[i],i) for i in range(3)).expand() == 0
    fields = [(e,b)]
    for _ in range(5):
        E,B = fields[-1]
        fields.append((curl(B),-curl(E)))

    def derivative(k, projection):
        return sum(comb(k,i)*sum(projection(a,h) for a,h in
                   zip(fields[i],fields[k-i])) for i in range(k+1))

    def M(n,k):
        return integral(derivative(k,lambda a,b:a.dot(b))/2,n)

    def R(n,k):
        return integral(derivative(k,lambda a,b:X.dot(a)*X.dot(b)),n-2)

    U = M(0,0)
    flux = integral(X.dot(e.cross(b)),-1)
    raw = M(5,5)/120
    first = R(1,1)/2
    third = R(3,3)/8
    assert U > 0 and M(1,1) == flux and abs(flux) <= U
    assert M(3,3) == 6*flux-3*R(1,1)
    assert raw+first+third == flux
    print(label, "U =",U,"raw =",raw,"R1'/2 =",first,"R3'''/8 =",third,
          "radial current =",flux,"normalized =",s.simplify(flux/U))
    return raw,first,third,flux,U


def rays():
    t = s.Symbol("t", real=True)
    b = s.Symbol("b", positive=True)
    r = s.sqrt(b*b+t*t)
    u = t/r
    assert s.simplify((r**5).diff(t,5)/120-(15*u-10*u**3+3*u**5)/8)==0
    half = s.simplify((15*u-10*u**3+3*u**5).subs({b:s.sqrt(3),t:1})/8)
    assert half == s.Rational(203,256)
    print("Off-axis ray factor at radial velocity c/2 =",half)


def stability():
    a,b = [sqrt(33+sgn*sqrt(56320)/10) for sgn in (-1,1)]
    edges = [-10,-b,-a,a,b,10]
    f = lambda t: t**5-110*t**3+2629*t
    limit = -f(b)

    def ages(K):
        result = []
        for j,(lo,hi) in enumerate(zip(edges,edges[1:])):
            if abs(f(lo)-K)<1e-8:
                root = lo
            elif abs(f(hi)-K)<1e-8:
                root = hi
            else:
                for _ in range(60):
                    mid = (lo+hi)/2
                    if (f(mid)<K)==(j%2==0):
                        lo = mid
                    else:
                        hi = mid
                root = (lo+hi)/2
            result.append(root+10)
        return result

    for i in range(-500,501):
        K = limit*i/500
        seq = ages(K)
        for k,expected in enumerate((0,220,0,13684,5*K),1):
            assert abs(sum((t-10)**k for t in seq)-expected)<1e-7
    print("1001 real-valued histories pass the moment checks.")
    for K in (0,-2520,-limit):
        print("Change in oldest age for K plus one at",K,":",
              ages(K+1)[-1]-ages(K)[-1])


def histories():
    def sums(seq):
        return tuple(sum(i**k for i in seq) for k in range(1,7))
    f = x**5-110*x**3+2629*x
    a,b = [s.sqrt(33+sign*s.sqrt(56320)/10) for sign in (-1,1)]
    bound = -f.subs(x,b)
    assert f.subs(x,a)>bound>2960
    print("Allowed |K| <=",bound.evalf(16))
    p = 5*x**5 + 2200*x**3 + 68420*x
    for t in (0,64,65,100):
        mid = p.subs(x,10+t)
        print("Elapsed",t,"raw tolerance threshold in ppm",float(12600*10**6/mid))
        assert (int(mid) < 12600*10**6) == (t <= 64)
    print("1 ppm crossover",s.nsolve(p-12600*10**6,x,75)-10)
    for seq,K in [((1,5,9,17,18),-2520), ((2,3,11,15,19),2520)]:
        w = tuple(t-10 for t in seq)
        assert sums(w)[:5] == (0,220,0,13684,5*K)
        assert s.expand(s.prod(x-t for t in w)-f+K)==0
        assert sums(seq)[4] == 3384200+5*K
        print(seq,"central sums =",sums(w)[:5],"raw fifth sum =",sums(seq)[4])
    # Distinct histories, same first five moments and equal packet energies.
    A,B = (2,3,11,13,21,22),(1,6,7,17,18,23)
    assert sums(A)[:5] == sums(B)[:5] and sums(A)[5] != sums(B)[5]
    print("Six-packet sums",sums(A),sums(B))
    # Even with five packets, unequal weights can hide different ages.
    # Add a common positive measure to the even and odd binomial sums.
    left = {1:1,3:15,5:15,7:1,2:1}
    right = {2:7,4:20,6:6}
    # Add weight at 1 and 7 to both, so both supports have size five.
    for m in [left,right]:
        for j in (1,7):
            m[j] = m.get(j,0)+1
    def p(m,k):
        return sum(v*i**k for i,v in m.items())
    assert len(left)==len(right)==5
    assert all(p(left,k)==p(right,k) for k in range(6))
    print("Unknown weights, equal moments through order five:",left,right)


if __name__ == "__main__":
    histories()
    stability()
    rays()
    v = s.Matrix([-y,x,0])
    B = curl(r2*v)
    out = check_field("Outward",v,B)
    inc = check_field("Reversed",v,-B)
    assert out[-1] == inc[-1] and out[3]>0
    assert all(a == -b for a,b in zip(out[:4],inc[:4]))
    zero = check_field("Pure electric",v,s.zeros(3,1))
    assert zero[0] == zero[3] == 0
    check_field("Balanced integrated current",v,curl(v))
