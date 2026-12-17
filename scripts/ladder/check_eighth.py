"""Python 3 + SymPy. Run without -O. No other local modules required.
Checks six equal-weight ages, one-sample recovery, resolution and the
Maxwell correction via exact Taylor coefficients of the fields at t=0.
"""
from itertools import combinations_with_replacement
from math import comb, sqrt
import sympy as s

x, y, z = xyz = s.symbols("x y z", real=True)
r2 = x*x + y*y + z*z
pos = s.Matrix(xyz)
A = (2,3,11,13,21,22)
B = (1,6,7,17,18,23)
limit = 4*91**3/27


def sums(seq, n):
    return tuple(sum(t**j for t in seq) for j in range(1,n+1))


def tag(u):
    return (u**3 - 91*u)**2


def ages(K):
    """Invert on the three monotone branches of the squared cubic for u >= 0."""
    edges = [0,sqrt(91/3),sqrt(91),12]
    half = []
    for j, (lo,hi) in enumerate(zip(edges,edges[1:])):
        if K == 0:
            u = edges[0] if j==0 else edges[2]
        elif K == limit and j<2:
            u = edges[1]
        else:
            for _ in range(58):
                mid = (lo+hi)/2
                if (tag(mid)<K) == (j!=1):
                    lo = mid
                else:
                    hi = mid
            u = (lo+hi)/2
        half.append(u)
    return [12-u for u in reversed(half)] + [12+u for u in half]


def histories():
    for seq,K in [(A,8100),(B,108900)]:
        xs = [v-12 for v in seq]
        assert sums(xs,6)==(0,364,0,33124,0,3014284+6*K)
        assert s.expand(s.prod(x-t for t in xs)-tag(x)+K)==0
        assert all(tag(t)==K for t in xs)
        print(seq,"raw =",sums(seq,6),"centered =",sums(xs,6),"K =",K)
    # Even characteristic polynomial forces +/- pairs. One squared
    # offset is at most 364/2. Enumerate all integral magnitudes,
    # allowing zero and repeats. No arbitrary search cutoff.
    witnesses = []
    for w in combinations_with_replacement(range(14),3):
        if sum(u**2 for u in w)==182 and sum(u**4 for u in w)==16562:
            witnesses.append(w)
    assert witnesses == [(1,9,10),(5,6,11)]
    print("All integer magnitudes:",witnesses)
    worst, worst_direct = 0,0
    for i in range(1001):
        K = limit*(i/1000)
        seq = ages(K)
        xs = [v-12 for v in seq]
        assert max(abs(p-q) for p,q in zip(sums(xs,6),
            (0,364,0,33124,0,3014284+6*K))) < 1e-6
        for v in xs:
            disc = sqrt(max(0.0,364-3*v*v))
            roots = (v,(-v+disc)/2,(-v-disc)/2)
            direct = sorted(12+sign*r for r in roots for sign in (-1,1))
            worst_direct = max(worst_direct,max(abs(a-b) for a,b in zip(seq,direct)))
            measured = tag(v)
            assert abs(measured-K) < 1e-7
            # Snap only floating-point roundoff at the two double roots.
            trial = 0 if measured<1e-12 else (limit if abs(measured-limit)<1e-8 else measured)
            worst = max(worst,max(abs(a-b) for a,b in zip(seq,ages(trial))))
    assert worst < 1e-7
    assert worst_direct < 1e-6
    print("6006 one-flash reconstructions. Largest age error (ticks):",worst)
    print("Direct quadratic formula maximum age error (ticks):",worst_direct)
    p = 6*x**6+5460*x**4+496860*x**2+3365284
    for seq,delta in [(A,-302400),(B,302400)]:
        assert s.expand(sum((x+t-12)**6 for t in seq)-p-delta)==0
    time = s.nsolve(p-302400*10**6,x,60)-12
    print("1 ppm crossover (elapsed ticks):",time)
    print("Last whole tick of guaranteed separation:",int(time))
    assert p.subs(x,12+int(time))<302400*10**6<p.subs(x,13+int(time))
    # No common support, matching through order six.
    U = (1,19,28,59,65,90,102)
    V = (2,14,39,45,76,85,103)
    assert sums(U,6)==sums(V,6)
    print("Seven-flash sums:",sums(U,7),sums(V,7))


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
    for _ in range(6):
        E,H = fields[-1]
        fields.append((curl(H),-curl(E)))

    def derivative(k,radial=False):
        def product(v,w):
            return pos.dot(v)*pos.dot(w) if radial else v.dot(w)/2
        return sum(comb(k,j)*sum(product(v,w) for v,w in
                   zip(fields[j],fields[k-j])) for j in range(k+1))

    U = integrate(derivative(0))
    raw = integrate(r2**3*derivative(6))/(720*U)
    term2 = integrate(derivative(2,True))/(3*U)
    term4 = integrate(r2*derivative(4,True))/(30*U)
    assert U>0 and raw+term2+term4==1
    print(label,"raw, R2, R4, total:",raw,term2,term4,raw+term2+term4)
    return raw,term2,term4


if __name__=="__main__":
    histories()
    v = s.Matrix([-y,x,0])
    zero = s.zeros(3,1)
    field("swirl",v,zero)
    field("z times swirl",z*v,zero)
    field("curl of swirl",curl(v),zero)
    out = field("outward",v,curl(r2*v))
    inc = field("reversed",v,-curl(r2*v))
    assert out==inc
