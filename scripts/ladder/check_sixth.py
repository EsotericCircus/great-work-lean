"""Run with Python 3 and SymPy. Exact checks, no floating point quadrature.

The Maxwell check computes time derivatives of the fields directly from
the curl equations, without the stress-tensor moment identity under test.
Use units c = epsilon_0 = 1. All field polynomials multiply exp(-r^2/2).
Every printed spatial integral omits the same factor pi^(3/2).
"""
from itertools import combinations_with_replacement
from math import comb
import sympy as s

x, y, z = xyz = s.symbols('x y z', real=True)
r2 = x*x + y*y + z*z
pos = s.Matrix(xyz)


def deriv(p, i):
    """Strip the Gaussian back off after differentiating."""
    return (s.diff(p, xyz[i]) - xyz[i]*p).expand()


def curl(v):
    return s.Matrix([deriv(v[(i+2)%3], (i+1)%3) - deriv(v[(i+1)%3], (i+2)%3)
                     for i in range(3)])


def integrate(p):
    """Cartesian Gaussian integral of p * exp(-r^2), divided by pi^(3/2)."""
    total = s.S.Zero
    for powers, coeff in s.Poly(p.expand(), *xyz).terms():
        if all(d % 2 == 0 for d in powers):
            total += coeff*s.prod(s.factorial2(d-1)/2**(d//2) for d in powers)
    return s.simplify(total)


def maxwell(label, e0):
    assert sum(deriv(e0[i],i) for i in range(3)).expand() == 0
    E, B = [e0], [s.zeros(3,1)]
    for _ in range(4):
        E.append(curl(B[-1]))
        B.append(-curl(E[-2]))

    def density(k):
        return sum(comb(k,i)*(E[i].dot(E[k-i]) + B[i].dot(B[k-i]))
                   for i in range(k+1))/2

    U = integrate(density(0))
    M2dd = integrate(r2*density(2))
    M4dddd = integrate(r2**2*density(4))
    Jdd = 2*integrate(sum(pos.dot(F[1])**2 + pos.dot(F[0])*pos.dot(F[2])
                          for F in (E,B)))
    assert U > 0 and M2dd == 2*U
    assert M4dddd + 8*Jdd == 24*U
    print(f"{label}: U={U}, M2''={M2dd}, M4''''={M4dddd}, J''={Jdd}, "
          f"raw ratio={M4dddd/(24*U)}, corrected={(M4dddd+8*Jdd)/(24*U)}")
    return M4dddd/(24*U)


def histories():
    A, B = (1,5,9,17,18), (2,3,11,15,19)
    def moments(a):
        return tuple(sum(v**k for v in a) for k in range(1,6))
    print("Raw sums:", moments(A), moments(B))
    # Each |age - 10|^4 <= 13684 < 11^4. No imposed age cut-off.
    assert 10**4 <= 13684 < 11**4
    solutions = []
    for a,b,c,d in combinations_with_replacement(range(-10,11),4):
        e = -(a+b+c+d)
        if d <= e <= 10:
            ages = tuple(v+10 for v in (a,b,c,d,e))
            if moments(ages)[:4] == (50,720,11600,195684):
                solutions.append(ages)
    assert solutions == [A,B]
    print("All integer solutions:", solutions)
    # Real ages are roots shifted by 10. The constant term is free.
    f = x**5-110*x**3+2629*x
    a,b = [s.sqrt(33 + sign*s.sqrt(56320)/10) for sign in (-1,1)]
    limit = -f.subs(x,b)
    assert 0 < limit < f.subs(x,a)
    assert f.subs(x,9) < limit < f.subs(x,10)
    top = s.nsolve(f-limit, x, 9, prec=35)
    print("Sharp real oldest-age bounds:", (10+b).evalf(14), (10+top).evalf(14))
    assert s.factor(f-2520) == (x-9)*(x-5)*(x-1)*(x+7)*(x+8)
    print("Extra real history at zero constant:", s.nroots(f.subs(x,x-10)))
    # Compare the two sides of the observed mean, in single-packet units.
    for seq in (A,B):
        sides = [sum((v-10)**4 for v in seq if side*(v-10)>0) for side in (-1,1)]
        print("Fourth powers on younger and older sides:", sides, "difference:", sides[1]-sides[0])


if __name__ == "__main__":
    histories()
    swirl = s.Matrix([-y,x,0])
    assert maxwell("swirl", swirl) == -s.Rational(5,3)
    maxwell("z times swirl", z*swirl)
    maxwell("curl of swirl", curl(swirl))
