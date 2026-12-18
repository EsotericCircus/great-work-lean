"""Standalone twelfth-rung checks, Python 3.12 and SymPy. Run with assertions."""
from itertools import permutations
from collections import Counter
from itertools import combinations,product
from math import comb,lcm,log2
import sympy as s
E=(6,7,134,183,243,385,445,494,621,622)
F=(1,13,126,214,215,413,414,502,615,627)
x=s.Symbol('x')
def hist(X,m): return Counter(v%m for v in X)
def blind(m):return hist(E,m)==hist(F,m)
def perfect(m):return not hist(E,m)&hist(F,m)
def rel(X,m,k):
    return Counter(tuple((b-a)%m for b in bs) for a,*bs in product(X,repeat=k))
def stats(a,b):
    assert a.total()==b.total()
    n=a.total()
    err=s.Rational((a&b).total(),2*n)
    info=sum(v*log2(2*v/(a[k]+b[k])) for k in a.keys()|b.keys()
             for v in [a[k],b[k]] if v)/(2*n)
    return 1-err,info

if not __debug__:
    raise RuntimeError("Remove -O to enable assertions")
x,y,z = xyz = s.symbols('x y z',real=True)
r2 = x*x+y*y+z*z
pos = s.Matrix(xyz)
K1,K2 = 25060081721896298246400,30747354425504307360000
H=y**5-243715*y**4+20072638563*y**3-643387822195585*y**2+7735064808206280736*y
gap=K2-K1


def powers(X,n):
    return [sum(a**j for a in X) for j in range(n+1)]


def histories():
    assert powers(E,9)==powers(F,9)
    P=10*x**10+21934350*x**8+8085724121580*x**6+726639605157057900*x**4+14497203252159973981710*x**2+30341511190700615375678150
    for seq,k,sign in [(E,K1,-1),(F,K2,1)]:
        xs=[v-314 for v in seq]
        assert xs==[-v for v in reversed(xs)]
        assert s.expand(s.prod(x-v for v in xs)-H.subs(y,x*x)+k)==0
        assert s.expand(sum((x+v)**10 for v in xs)-P-sign*5*gap)==0
        assert all(H.subs(y,v*v)==k for v in xs)
        print("Ages",seq,"raw tenth",powers(seq,10)[-1],"centered sums",powers(xs,10))
    assert powers(F,10)[-1]-powers(E,10)[-1]==10*gap==56872727036080091136000
    assert P.subs(x,340)<5*gap*10**6<P.subs(x,341)
    print("1 ppm crossover",s.nsolve(P/(5*gap*10**6)-1,x,341,prec=40)-314)
    # Isolate critical points and bound H on each rational interval.
    boxes=s.intervals(H.diff(y),eps=s.Rational(1,10**26))
    assert len(boxes)==4
    bounds=[]
    for (lo,hi),mult in boxes:
        assert 0<lo<hi<314**2 and mult==1
        ends=[(coef*lo**j,coef*hi**j) for (j,),coef in s.Poly(H,y).terms()]
        low=sum(min(t) for t in ends)
        high=sum(max(t) for t in ends)
        assert high-low<1
        bounds.append((low,high))
        print("Critical squared age and H",lo.evalf(20),low.evalf(26))
    a,b,c,d=bounds
    assert 0<b[1]<d[0]<d[1]<K1<K2<a[0]<a[1]<c[0]
    assert H.subs(y,314**2)>a[1] and not s.ground_roots(H.diff(y),y)
    hits=Counter(int(H.subs(y,v*v)) for v in range(1,314))
    assert sorted(k for k,n in hits.items() if n==5)==[K1,K2]
    print("Integer keys",K1,K2)
    # Exact symbolic companion matrix for centered roots, H(x^2) = K.
    K=s.Symbol("K")
    mat=s.zeros(10)
    for i in range(9):
        mat[i+1,i]=1
    mat[:,9]=s.Matrix([K,0,-7735064808206280736,0,643387822195585,0,-20072638563,0,243715,0])
    assert mat.charpoly().all_coeffs()==s.Poly(H.subs(y,x*x)-K,x).all_coeffs()
    for j in range(21):
        m=s.expand((mat**j).trace()/10)
        for seq,k in [(E,K1),(F,K2)]:
            assert 10*m.subs(K,k)==sum((v-314)**j for v in seq)
        assert m.diff(K,2)==(0 if j<20 else 2)
        assert (m.subs(K,K1)+m.subs(K,K2))/2-m.subs(K,(K1+K2)//2)==(0 if j<20 else (gap//2)**2)
    print("Blend gap at 20",(gap//2)**2)
    for weights in [(1,-1),(2,-1,-1)]:
        profiles=[]
        for X in (E,F):
            vals=[sum(a*w for a,w in zip(draw,weights)) for draw in product(X,repeat=len(weights))]
            profiles.append([s.Rational(p,len(vals)) for p in powers(vals,10)])
        assert profiles[0][:10]==profiles[1][:10]
        assert profiles[1][10]-profiles[0][10]==sum(w**10 for w in weights)*gap
        print("Relative timestamps",weights,"means of tenth powers",profiles[0][10],profiles[1][10],"gap",profiles[1][10]-profiles[0][10])


def receiver():
    assert blind(2) and blind(7) and blind(9)
    assert min(m for m in range(1,628) if perfect(m))==25
    assert [(a,b) for a,b in combinations(range(2,10),2) if blind(a) and blind(b)
            and perfect(lcm(a,b))]==[(7,9)]
    for m,acc in [(14,[s.Rational(7,10),s.Rational(29,50),s.Rational(313,500)]),
                  (63,[1,s.Rational(19,25),s.Rational(221,250)])]:
        a,b=hist(E,m),hist(F,m)
        print("Joint period",m,sorted(a.items()),sorted(b.items()))
        rows=[stats(a,b)]+[stats(rel(E,m,k),rel(F,m,k)) for k in (2,3)]
        print("Calibrated single, unknown phase pairs and triples",rows)
        assert [r[0] for r in rows]==acc
        if m==63:
            assert len(a)==8 and len(b)==10
            for X,expected in [(E,(8,4,4,0)),(F,(4,1,0,1))]:
                assert tuple(rel(X,m,2)[j,] for j in (1,2,17,9))==expected
        overlaps=[]
        for d in range(m):
            shifted=hist([t+d for t in F],m)
            overlaps.append((a&shifted).total())
            for X in (E,F):
                h=hist([v+d for v in X],m)
                def pattern(i,j):
                    return sum(h[t]*h[(t+i)%m]*h[(t+j)%m] for t in range(m))
                assert pattern(1,4)==pattern(3,4)
                if m==63:
                    assert (pattern(1,4),pattern(1,2))==((2,4) if X==E else (1,0))
        print("Maximum shared distinct events and shifts",max(overlaps),[i for i,n in enumerate(overlaps) if n==max(overlaps)])
        assert max(overlaps)==(4 if m==63 else 8)
    # No replacement means different event identities, even if phases repeat.
    def distinct(X,k):
        return Counter(tuple((v-u)%63 for v in tail) for u,*tail in permutations(X,k))
    for k,expected in [(2,s.Rational(71,90)),(3,s.Rational(37,40))]:
        score=stats(distinct(E,k),distinct(F,k))
        print("Without replacement",k,score)
        assert score[0]==expected
    assert (hist(E,63)&hist([v+57 for v in F],63))==Counter([7,54,55,57])
    # Worst-case substitutions of whole paired readings, unordered records.
    # Construct ambiguous records at the exact boundary k=4+2e.
    a,b=hist(E,63),hist([v+57 for v in F],63)
    shared=a&b
    for e in range(4):
        obs=shared+Counter(sorted((a-shared).elements())[:e])+Counter(sorted((b-shared).elements())[:e])
        assert obs.total()==4+2*e and (obs-a).total()==(obs-b).total()==e
        print("Ambiguous at",e,"errors:",sorted(obs.elements()))
    assert Counter((u%7,v%9) for u,v in product(E,repeat=2))==Counter((u%7,v%9) for u,v in product(F,repeat=2))


def next_examples():
    # Integer lift by a 202-tick translation followed by common cancellations.
    a=Counter(E)+Counter(t+202 for t in F)
    b=Counter(F)+Counter(t+202 for t in E)
    G,L=[sorted(h.elements()) for h in (a-b,b-a)]
    assert len(G)==len(set(G))==16 and L==[830-t for t in reversed(G)]
    assert powers(G,10)==powers(L,10)
    assert powers(G,11)[11]-powers(L,11)[11]==11*202*10*gap
    print("Integer successors",G,L,"gap",11*202*10*gap)
    # Exact real roots. 2*T_11(x/2) = +/- 1, translated by 3.
    f=s.expand(2*s.chebyshevt(11,x/2))
    print("Centered degree eleven",f)
    power=[]
    for sign in (1,-1):
        poly=s.Poly(f-sign,x)
        assert poly.count_roots(-2,2)==11
        mat=s.zeros(11)
        for i in range(10):
            mat[i+1,i]=1
        mat[:,10]=s.Matrix([-poly.nth(i) for i in range(11)])
        assert mat.charpoly().all_coeffs()==poly.all_coeffs()
        power.append([((mat+3*s.eye(11))**j).trace() for j in range(1,12)])
    assert power[0][:-1]==power[1][:-1] and power[0][-1]-power[1][-1]==22
    print("Eleven real ages, raw power sums",power)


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
    for _ in range(10):
        E,H = fields[-1]
        fields.append((curl(H),-curl(E)))

    def derivative(k,radial=False):
        def product(v,w):
            return pos.dot(v)*pos.dot(w) if radial else v.dot(w)/2
        return sum(comb(k,j)*sum(product(v,w) for v,w in
                   zip(fields[j],fields[k-j])) for j in range(k+1))

    U = integrate(derivative(0))
    raw = integrate(r2**5*derivative(10))/(3628800*U)
    term2 = integrate(derivative(2,True))/(3*U)
    term4 = integrate(r2*derivative(4,True))/(30*U)
    term6 = integrate(r2**2*derivative(6,True))/(840*U)
    term8 = integrate(r2**3*derivative(8,True))/(45360*U)
    total = raw+term2+term4+term6+term8
    assert U>0 and total==1
    print(label,"raw, R2, R4, R6, R8, total",raw,term2,term4,term6,term8,total)
    return raw,term2,term4,term6,term8


if __name__=="__main__":
    print("SymPy",s.__version__)
    histories()
    receiver()
    next_examples()
    b,c,t = s.symbols("b c t", real=True)
    assert s.diff((b**2+c**2*(t+x)**2)**5,t,10)==3628800*c**10
    v = s.Matrix([-y,x,0])
    zero = s.zeros(3,1)
    field("swirl",v,zero)
    field("z times swirl",z*v,zero)
    field("curl of swirl",curl(v),zero)
    out = field("outward",v,curl(r2*v))
    inc = field("reversed",v,-curl(r2*v))
    assert out==inc
    print("All checks passed")
