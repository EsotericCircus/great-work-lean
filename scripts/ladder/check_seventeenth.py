"""Seventeenth rung. Standalone Python 3.12 and SymPy. Run without -O.
All root enclosures and timing comparisons use rational numbers.
"""
from functools import lru_cache
from collections import Counter
from itertools import permutations, product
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

A=(1,12,30,33,63,66,76,85,91,129,130,132,141,142,144,174,181,186,189,207,211,214,223,225,243,255,259,264,268,270,289,304,307,318,322,325,337,343,348,354,387,390,396,400,412,415,448,456,466,469,499,501)
B=tuple(505-a for a in reversed(A))
G=214748241638128787873636352000000
P,Q=[s.prod(x+505-2*t for t in seq).expand() for seq in (A,B)]
C=s.expand(2*s.chebyshevt(15,x/2))
M=(P+Q)/2
N=10**55
records=[]

def record(family,side,intervals):
    """All exported enclosures are for positive ages in ticks."""
    def fmt(v):
        return f"{v//N}.{v%N:055d}"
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


def mixture(L,R,order,dimension):
    """Compare power sums, omitting the common normalization by dimension."""
    d=dimension
    middle=(L+R)/2
    assert s.degree(L-R,x)==d-order
    u,v,w=[newton(p,2*order) for p in (L,R,middle)]
    assert u[:order]==v[:order] and u[order]!=v[order]
    assert all(u[j]+v[j]==2*w[j] for j in range(2*order))
    assert u[-1]+v[-1]!=2*w[-1]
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


def boxes(poly):
    """Centered roots enclosed by multiples of 1/N, strictly inside (-2,2)."""
    b=[]
    for (lo,hi),mult in s.intervals(poly,eps=s.Rational(1,N*10)):
        assert mult==1 and -2<lo<=hi<2
        b.append((int(s.floor(N*lo)),int(s.ceiling(N*hi))))
    assert len(b)==15
    return b


def validate(X):
    assert all(-2*N<l<=r<2*N for l,r in X)
    assert all(a[1]<b[0] for a,b in zip(X,X[1:]))



scale=10**112
def mirror(T):
    return [(-hi,-lo) for lo,hi in reversed(T)]


def reverse_boxes(levels):
    """Preimages of levels under P(300x)/scale. Certified by sign changes."""
    roots=[2*a-505 for a in A]
    edges=[-505]+[(a+b)//2 for a,b in zip(roots,roots[1:])]+[505]
    assert all((-1)**i*P.subs(x,p)>2*scale for i,p in enumerate(edges))
    rootsN=[r*N for r in roots]
    def value(j):
        u=300*j
        parts=[u-r for r in rootsN]
        while len(parts)>1:
            parts=[a*b for a,b in zip(parts[::2],parts[1::2])]+(parts[-1:] if len(parts)%2 else [])
        return parts[0]
    out=[]
    for i,(a,b) in enumerate(zip(edges,edges[1:])):
        sign=1 if i%2 else -1
        def bracket(target):
            low,high=a*N//300,b*N//300
            goal=target*scale*N**51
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


def offsets(L,R=None):
    if R is None:
        # Mirrored rival. Each unordered nondouble yields two alignments.
        w=sorted((a+c,b+d,i,j) for i,(a,b) in enumerate(L)
                 for j,(c,d) in enumerate(L) if i<=j)
    else:
        w=sorted((a-d,b-c,i,j) for i,(a,b) in enumerate(L) for j,(c,d) in enumerate(R))
    print("Separated windows",len(w),"conflicts",sum(t[1]>=u[0] for t,u in zip(w,w[1:])))
    assert all(t[1]<u[0] for t,u in zip(w,w[1:]))
    assert all(a>0 or b<0 for a,b,i,j in w) and w[-1][1]-w[0][0]<8*N
    for k in ([2] if R is None else [2,3]):
        lo=min(w[i+k-1][0]-w[i][1] for i in range(len(w)-k+1))
        hi=10*N
        for i in range(len(w)-k+1):
            if w[i+k-1][1]-w[i][0]>=hi:
                continue
            r=w[i:i+k]
            if R is None:
                ok=len({v for p in r for v in p[2:]})>=3
            else:
                ok=(len({v[2] for v in r})==k and len({v[3] for v in r})==k)
            if ok:
                hi=r[-1][1]-r[0][0]
                pair=[v[2:] for v in r]
        print(" k",3 if R is None else k,"witness",pair,"threshold*4*N",lo,hi,"about",float(F(lo,4*N)))
        assert lo>0 and hi-lo<100


def compose(p):
    return s.Poly(p,x).compose(s.Poly(300*C,x)).monic().as_expr()


def direct():
    L=sorted(interval for t in A for interval in boxes(300*C-(2*t-505)))
    R=mirror(L)
    assert len(L)==780
    validate(L)
    validate(R)
    print("Direct")
    offsets(L)
    p,q=compose(P),compose(Q)
    delta,excess=mixture(p,q,225,780)
    assert delta==F(G,52*150**15)
    print("Direct order 225",delta,float(delta),"formal midpoint excess at 450",float(excess))
    return L,R,p,q
def integer_clocks():
    from math import lcm
    assert powers(A,14)==powers(B,14) and powers(B,15)[-1]-powers(A,15)[-1]==G
    assert Q==P.subs(x,-x)
    assert s.Poly(P-Q,x).degree()==37 and s.Poly(P-Q,x).LC()*15==2**15*G
    for side,seq in [("A",A),("B",B)]:
        record("integer",side,[(v*N,v*N) for v in seq])
        print("Integer",side,seq,"p15",powers(seq,15)[-1])
    diffs=Counter(a-b for a in A for b in B)
    assert max(diffs.values())==24 and sorted(k for k,v in diffs.items() if v==24)==[-150,27]
    periods=[m for m in range(2,505) if hist(A,m)==hist(B,m)]
    print("Blind single-clock periods",periods)
    pairs=[]
    for i in periods:
        for j in periods:
            if i>=j or j>24:
                continue
            m=lcm(i,j)
            a,b=hist(A,m),hist(B,m)
            if a&b:
                continue
            h=max((a&hist(B,m,k)).total() for k in range(m))
            pairs.append((h,j,i,m))
    assert min(pairs)==(24,24,23,552)
    print("Best calibrated disjoint pair of individually blind clocks minimizing worst overlap, then longest period",min(pairs))
    for m in (63,377,437,527,552,1024):
        a,b=hist(A,m),hist(B,m)
        ovs=[(a&hist(B,m,i)).total() for i in range(m)]
        assert relative(A,m,2,True)==relative(B,m,2,True)
        assert relative(A,m,2,False)==relative(B,m,2,False)
        t,u=relative(A,m,3,True),relative(B,m,3,True)
        ds=accuracy(t,u)[0]
        rep=accuracy(relative(A,m,3,False),relative(B,m,3,False))[0]
        print("Cycle",m,"calibrated",accuracy(a,b)[0],"distinct, repeat triples",ds,rep,"max",max(ovs),"shifts",[i for i,v in enumerate(ovs) if v==max(ovs)])
        if m==437:
            assert not a&b and len(a)==len(b)==52
            assert max(ovs)==ovs[287]==25 and ds==F(3087,4420) and rep==F(48307,70304)
            assert (t[4,6],t[2,6],u[4,6],u[2,6])==(1,0,0,1)
            assert [(v,(v-150)%m) for v in B if (v-150)%m in a and v-150 not in A]==[(109,396)]
            print("Clock overlap at -150",sorted((a&hist(B,m,-150)).elements()))
        if m==552:
            assert max(ovs)==24 and not a&b
    # Third-order spectrum: normalized by 52^3. Count powers of a primitive 437th root.
    def counts(T):
        return Counter((23*a+19*b-42*c)%437 for a,b,c in product(T,repeat=3))
    a,b=counts(A),counts(B)
    assert a==counts([v+177 for v in A])
    assert a==Counter({(-i)%437:k for i,k in b.items()})
    rem=s.rem(sum((a[i]-b[i])*x**i for i in range(437)),s.cyclotomic_poly(437,x),x)
    assert rem!=0
    print("Bispectrum difference nonzero. Cyclotomic remainder degree",s.degree(rem,x))
    for t in a,b:
        print("Imaginary part, approximation",s.N(sum(n*s.sin(2*s.pi*i/437) for i,n in t.items())/52**3,14))


def score(t,n):
    a,b=2,t
    for _ in range(n):
        a,b=b,t*b-a
    return a


def evaluate(poly,ps):
    return sum(v*ps[i] for (i,),v in s.Poly(poly,x).terms())


def phase(p,q):
    d=F(G,52*150**15)
    targets=[sum(score(F(2*t-505,300),15) for t in seq)/52 for seq in (A,B)]
    assert targets==[-d/2,d/2]
    for v,poly in zip(targets,(p,q)):
        assert evaluate(2*s.chebyshevt(225,x/2),newton(poly,225))/780==v
    print("C225 scores",targets,"full centered timing tolerance",float(d/(4*225**2)))
    assert s.expand(2*s.chebyshevt(3,s.chebyshevt(5,x/2))-C)==0
    assert s.expand(2*s.chebyshevt(5,s.chebyshevt(3,x/2))-C)==0


def rounded(label,L,R,same_direction_only=False):
    print(label,"grid bins, calibrated overlap, maximum translated overlap, including reversal")
    for grid in (1,16,256,4096,65536,10**6,10**7,10**8,10**10,10**12,10**24,10**36,10**49):
        def quantize(T):
            h=Counter()
            for lo,hi in T:
                v=(grid*lo+N//2)//N
                assert v*N-N//2 < grid*lo <= grid*hi < v*N+N//2
                h[v]+=1
            return h
        a,b=quantize(L),quantize(R)
        positive=align(a,b)
        both=max(positive,align(a,Counter({-i:n for i,n in b.items()}))) if not same_direction_only else len(L)
        print(label,grid,(a&b).total(),positive,both)


def reverse_polys(curve,sign):
    coeff=s.Poly(C,x).all_coeffs()
    outer=s.Poly(sum(int(v)*scale**i*x**(15-i) for i,v in enumerate(coeff)),x)
    return outer.compose(s.Poly(curve,x)).as_expr()-sign*scale**15


def controls(plus,minus):
    # In coordinates y=300*x. Each outer C15 level has 52 preimages.
    u=reverse_boxes(plus)
    v=reverse_boxes(minus)
    for T in (u,v):
        assert len(T)==780
        validate(T)
    f,g=reverse_polys(P,1),reverse_polys(P,-1)
    r=g.subs(x,-x)
    assert r==reverse_polys(Q,-1)
    assert mixture(f,r,15,780)[0]/300**15==F(G,52*150**15)
    print("Reverse P+ against Q-, order 15")
    offsets(u,mirror(v))
    # The other candidate is the reflection in the preceding test.
    print("Shared P+ against P-, order 780")
    assert s.expand(g-f)==2*scale**15
    # Since the only difference is constant, Newton sums through 779 agree.
    assert s.degree(f,x)==780 and s.Poly(f,x).LC()==1
    assert s.Poly(C,x).count_roots(-2,2)==15
    offsets(u,v)
    rounded("reverse",u,mirror(v))
    rounded("shared",u,v)
    return u,v

def reality(p,q):
    assert mixture(P,Q,15,52)[0]==F(G*2**15,52)
    assert s.Poly(M,x).sqf_part().degree()==52
    assert s.Poly(M,x).count_roots(-s.oo,s.oo)==s.Poly(M,x).count_roots(-505,505)==22
    # Fit anchors only. Exact leading coefficients and sign brackets do the proof.
    nodes=[10335616907442,23212064214617,34528529469406,56073059221200,74250077250260,86118855375798,105013507256395,128724914024828,136528406903319,145271486306437,164696233308033,184442561569253,207802997399086,221550339669415,244013262544396,259473267590207,280211620787191,305202224422387,323675682320398,347821533945286,374498149701974,398284208387402,435139460273988,437963984282516,486301583729001,501088182629810]
    base=s.Poly(s.prod(x**2-s.Rational(n,10**12)**2 for n in nodes),x)
    fit=s.Poly.from_list(s.Poly(M,x).all_coeffs()[:26]+[round(t) for t in base.all_coeffs()[26:]],gens=x)
    edges=[0]+[(a+b)//(2*10**12) for a,b in zip(nodes,nodes[1:])]+[505]
    assert all((-1)**i*fit.eval(v)>0 for i,v in enumerate(edges))
    print('Lower bound',s.degree(M-fit.as_expr(),x))
    assert s.degree(M-fit.as_expr(),x)==26
    def target(l,r,k):
        return [F(w+v,2) for w,v in zip(newton(l,k),newton(r,k))]
    ps=target(p,q,509)
    middle=newton(compose(fit.as_expr()),390)
    assert ps[:390]==middle[:390] and ps[390]!=middle[390]
    assert target(P,Q,25)==newton(fit.as_expr(),25)
    print("Formal midpoint 22 of 52 real, 330 of 780 real. Actual witnesses match through 25 and 389.")
    factors=[-50121,-48701,-43754,-38845,-32489,-25014,-16932,-9003,0,9003,16932,25014,32489,38845,43754,48701]
    r=s.Poly(s.prod(100*x-j for j in factors),x)
    H=s.Poly(300*C,x)
    z0=s.Rational(39969889,20000000)
    a=H.eval(z0)
    d=H.diff().eval(z0)
    dd=H.diff().diff().eval(z0)
    assert 100*a>max(factors) and all(H.diff((x,k)).eval(z0)>0 for k in range(1,16))
    ys=[2*t-505 for t in A+B]
    w=[r.eval(v)**2/r.eval(a)**2/2 for v in ys]
    s0=sum(w)
    s1=sum(t*(v-a) for v,t in zip(ys,w))
    assert 0<s0<1 and s1>0
    h=r.compose(H)*((H-a).exquo(s.Poly(x-z0,x)))
    assert h.degree()==254 and h.eval(z0)==r.eval(a)*d
    square=h*h
    t0=evaluate(square,ps)/h.eval(z0)**2
    t1=evaluate(square*s.Poly(x-z0,x),ps)/h.eval(z0)**2
    assert t0==s0+s1*dd/d**2 and t1==s1/d and 0<t0<1 and t1>0
    print("Integer impossible by 33. Certificate",float(s0),float(s1))
    print("Direct impossible by 509. Certificate",float(t0),float(t1))


def successors():
    shift=44
    a=Counter(A)+Counter(v+shift for v in B)
    b=Counter(B)+Counter(v+shift for v in A)
    u,v=sorted((a-b).elements()),sorted((b-a).elements())
    assert len(u)==len(set(u))==len(v)==len(set(v))==88
    assert all(seq==[549-t for t in reversed(seq)] for seq in [u,v])
    assert powers(u,15)==powers(v,15)
    assert powers(u,16)[-1]-powers(v,16)[-1]==16*shift*G
    c=s.expand(2*s.chebyshevt(16,x/2))
    assert all(s.Poly(c-k,x).count_roots(-2,2)==16 for k in (1,-1))
    assert mixture(c+1,c-1,16,16)==(2,1)
    print("Next integer pair",u,v,"gap",16*shift*G,"continuous gap 32")


def experiment():
    integer_clocks()
    plus,minus=[boxes(C-k) for k in (1,-1)]
    assert plus==mirror(minus)
    assert mixture(C+1,C-1,15,15)==(2,1)
    print("Continuous, 15 real ages each")
    offsets(plus)
    rounded("simple",plus,minus,True)
    L,R,p,q=direct()
    phase(p,q)
    rounded("direct",L,R,True)
    reality(p,q)
    u,v=controls(plus,minus)
    for key,T in [("plus",plus),("minus",minus),("directA",L),("directB",R),("Pplus",u),("Pminus",v),("Qminus",mirror(v))]:
        record("continuous" if len(T)==15 else "nested",key,[(3*N+a,3*N+b) for a,b in T])
    successors()
    assert len(records)==4034
    if "--ages" in sys.argv:
        with open("Seventeenth-Ages.csv","x",encoding="utf8",newline="") as stream:
            writer=csv.writer(stream)
            writer.writerow(["family","side","age_rank","lower_ticks","upper_ticks"])
            writer.writerows(records)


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
    for _ in range(15):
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
    raw = integral(derivative(15),15)/1307674368000
    terms = [integral(derivative(j,True),j-2)/d for j,d in [(1,2),(3,8),(5,144),(7,5760),(9,403200),(11,43545600),(13,6706022400)]]
    assert U>0 and abs(F)<=U and raw+sum(terms)==F
    print(label,"raw, seven corrections and F in units of pi:",
          [s.simplify(z/s.pi) for z in (raw,*terms,F)])
    return raw,*terms,F


def fields():
    v = s.Matrix([-y,x,0])
    out=field("Outward",v,curl(r2*v))
    inc=field("Reversed",v,-curl(r2*v))
    assert out[-1]>0 and all(a==-b for a,b in zip(out,inc))
    assert field("Balanced",v,curl(v))[-1]==0
    assert field("Pure electric",v,s.zeros(3,1))==(0,)*9

if __name__=="__main__":
    print("SymPy",s.__version__)
    experiment()
    fields()
    print("All tests passed")
