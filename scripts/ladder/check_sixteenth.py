"""Sixteenth rung. Standalone Python 3.12 and SymPy. Run without -O.
All root enclosures and timing comparisons use rational numbers.
"""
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

U=(1,12,30,33,63,66,76,85,91,129,130,132,141,142,144,174,181,211,213,214,223,225,226,264,270,279,289,292,322,325,343,354)
V=(4,6,36,39,49,57,90,93,105,109,115,118,154,156,157,168,187,198,199,201,237,240,246,250,262,265,298,306,316,319,349,351)
gap=95443662950279461277171712000
P,Q=[s.prod(x+355-2*t for t in seq).expand() for seq in (U,V)]
M=(P+Q)/2
C=s.expand(2*s.chebyshevt(14,x/2))
N=10**44
records=[]
def record(family,side,intervals):
    """All exported enclosures are for positive ages in ticks."""
    def fmt(v):
        return f"{v//N}.{v%N:044d}"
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
    assert len(b)==14
    return b


def validate(X):
    assert all(-2*N<l<=r<2*N for l,r in X)
    assert all(a[1]<b[0] for a,b in zip(X,X[1:]))



def reversed_boxes(levels,curve,piv):
    """Solve curve(y)/scale = h for each h in levels.
    Compute enclosures of y/200 by certified sign changes on 32 branches.
    """
    edges=[-t for t in reversed(piv)]+[0]+piv
    coeff=[int(v) for v in s.Poly(curve,x).all_coeffs()]
    signs=[(curve).subs(x,t) for t in edges]
    assert len(edges)==33 and all(v*(-1)**i>2*scale for i,v in enumerate(signs))
    # Horner evaluation of N^32 * curve(200*j/N).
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
            goal=target*scale*N**31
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



def separation(L,R):
    # Rational, zero-based rank pairs. No shared endpoints or wrap.
    spans=sorted((a-d,b-c,i,j) for i,(a,b) in enumerate(L) for j,(c,d) in enumerate(R))
    assert all(lo>0 or hi<0 for lo,hi,i,j in spans)
    assert all(u[1]<v[0] for u,v in zip(spans,spans[1:]))
    assert spans[-1][1]-spans[0][0]<8*N
    print("Distinct cross differences",len(spans))
    for k in (2,3):
        # A lower bound follows from any k consecutive sorted entries.
        # An attaining window with distinct indices proves sharpness.
        lo=min(spans[i+k-1][0]-spans[i][1] for i in range(len(spans)-k+1))
        hi=10*N
        for i in range(len(spans)-k+1):
            if spans[i+k-1][1]-spans[i][0]>=hi:
                continue
            r=spans[i:i+k]
            if len({v[2] for v in r})==k and len({v[3] for v in r})==k:
                hi=r[-1][1]-r[0][0]
                pair=[v[2:] for v in r]
        print(" k",k,"witness",pair,"threshold*4*N in",lo,hi,"about",float(F(lo,4*N)))
        assert lo>0 and hi-lo<100


def compose(p):
    return s.Poly(p,x).compose(s.Poly(200*C,x)).monic().as_expr()


scale=10**63
pivP=[37,69,72,82,93,96,135,179,194,213,226,259,292,313,342,355]
pivQ=[30,42,45,83,122,131,141,157,172,208,249,267,280,313,345,355]


def reverse(curve,level):
    outer=s.Poly(sum(int(c)*x**(14-i)*scale**i for i,c in enumerate(s.Poly(C,x).all_coeffs())),x)
    return outer.compose(s.Poly(curve,x)).as_expr()-level*scale**14


def controls(plus,minus,zero):
    a,b,mid=[reversed_boxes(Z,P,pivP) for Z in (plus,minus,zero)]
    c=reversed_boxes(minus,Q,pivQ)
    for Z in a,b,c,mid:
        assert len(Z)==448
        validate(Z)
    # Test in y=200*x. Both signs on P, minus on Q.
    p1,p2,q=reverse(P,1),reverse(P,-1),reverse(Q,-1)
    delta,extra=mixture(q,p1,14,448)
    assert delta==F(gap*2**14,32)
    print("Reversed order, first gap at 14",delta/200**14)
    separation(a,c)
    delta,extra=mixture(p2,p1,448,448)
    assert delta==2*scale**14 and extra==scale**28
    print("Shared P inner. First difference 448. Mixture excess order 896.")
    separation(a,b)
    return a,b,c

def clocks():
    assert powers(U,13)==powers(V,13)
    assert powers(U,14)[-1]-powers(V,14)[-1]==gap
    for side,seq in (("U",U),("V",V)):
        assert list(seq)==[355-v for v in reversed(seq)]
        record("integer32",side,[(v*N,v*N) for v in seq])
        print("p14",side,powers(seq,14)[-1])
    assert align(Counter(U),Counter(V))==15
    for m in [7,9,19,23]:
        assert hist(U,m)==hist(V,m)
    for m in [63,90,119,341,437,800]:
        a,b=hist(U,m),hist(V,m)
        ovs=[(a&hist(V,m,t)).total() for t in range(m)]
        scores=[accuracy(relative(U,m,k,d),relative(V,m,k,d))[0] for k in (2,3) for d in (True,False)]
        print("cycle",m,"calibrated",accuracy(a,b)[0],"hidden (pairs distinct/repeats, triples distinct/repeats)",scores,"max",max(ovs))
        if m==437:
            assert not a&b
            assert scores==[F(637,992),F(653,1024),F(511,620),F(26455,32768)]
            assert max(ovs)==15 and [i for i,v in enumerate(ovs) if v==15]==[27,410]
            assert all([relative(T,m,2,True)[(v,)] for v in (18,112,130)]==[2,2,2] for T in [U,V])
            assert [relative(T,m,3,True)[(18,130)] for T in (U,V)]==[1,0]
            shifted=hist(V,m,27)
            common=a&shifted
            assert common==Counter(set(U)&{v+27 for v in V})
            print("Shared at +27",sorted(common))
            # 17 unmatched per side. Split into 8 and 9.
            h=common+Counter(sorted((a-common).elements())[:8])+Counter(sorted((shifted-common).elements())[:9])
            assert h.total()==32 and (h-a).total()==9 and (h-shifted).total()==8
            print("Nine substitutions can be ambiguous",sorted(h.elements()))
    # Pair and triple contrasts in the unwrapped base model.
    for weights in [(1,-1),(2,-1,-1)]:
        def total(T):
            return sum(sum(a*b for a,b in zip(weights,t))**14 for t in product(T,repeat=len(weights)))
        assert total(U)-total(V)==32**(len(weights)-1)*gap*sum(z**14 for z in weights)


def rounded(label,X,Y):
    print(label,"bins / calibrated overlap / maximum overlap")
    for q in [1,2,4,8,16,32,64,128,256,512,1024,4096,65536,10**6,10**7,10**8,10**9,10**10,10**11,10**12,10**15,10**18,10**20,10**24,10**30,10**33]:
        def quantize(Z):
            h=Counter()
            for a,b in Z:
                v=(q*a+N//2)//N
                assert v*N-N//2 < q*a <= q*b < v*N+N//2
                h[v]+=1
            return h
        a,b=quantize(X),quantize(Y)
        overlap=align(a,b)
        print(label,q,(a&b).total(),overlap)


def score(t,n):
    # 2 T_n(t/2), without arccos.
    a,b=2,t
    for _ in range(n):
        a,b=b,t*b-a
    return a


def evaluate(poly,powers):
    return sum(v*powers[i] for (i,),v in s.Poly(poly,x).terms())


def nested():
    assert C==x**14-14*x**12+77*x**10-210*x**8+294*x**6-196*x**4+49*x**2-2
    assert mixture(C+1,C-1,14,14)==(2,1)
    plus,minus,zero=[boxes(C-k) for k in (1,-1,0)]
    for Z in (plus,minus,zero):
        validate(Z)
    print("Continuous 14 ages per side. Pure gap 2, mixture excess 1 at 28")
    separation(plus,minus)
    rounded("real14",plus,minus)
    L,R=[sorted(box for t in seq for box in boxes(200*C-(2*t-355))) for seq in (U,V)]
    assert len(L)==len(R)==448
    for Z in L,R:
        validate(Z)
        assert all(a==-d and b==-c for (a,b),(c,d) in zip(Z,reversed(Z)))
    p,q=compose(P),compose(Q)
    delta,ex=mixture(q,p,196,448)
    assert delta==F(gap,32*100**14)
    print("Direct nesting 448. First gap at 196",delta,float(delta),"formal midpoint excess at 392",float(ex))
    # Cross-check phase scores in the small and expanded polynomials.
    base=[sum(score(F(2*t-355,200),14) for t in T)/32 for T in (U,V)]
    assert base[0]-base[1]==delta
    print("C196 scores",[(v,float(v)) for v in base])
    for T,poly in zip(base,(p,q)):
        assert evaluate(s.chebyshevt(196,x/2)*2,newton(poly,196))/448==T
    print("Full-record centered error sufficient bound",float(delta/4/196**2))
    separation(L,R)
    rounded("direct",L,R)
    real_histories(p,q)
    a,b,c=controls(plus,minus,zero)
    rounded("reverse",a,c)
    rounded("shared",a,b)
    for name,Z in zip(("plus14","minus14","directU","directV","Pplus","Pminus","Qminus"),(plus,minus,L,R,a,b,c)):
        record(name,"positive" if name in ("plus14","Pplus") else "negative" if name in ("minus14","Pminus","Qminus") else name[-1],[(3*N+lo,3*N+hi) for lo,hi in Z])

def real_histories(p,q):
    # Lower bound from a 32-real-root completion through 21.
    # Coefficients found by numerical fitting and certified exactly here.
    assert mixture(Q,P,14,32)[0]==F(gap*2**14,32)
    assert s.Poly(M,x).count_roots(-s.oo,s.oo)==s.Poly(M,x).count_roots(-355,355)==12
    assert s.Poly(M,x).sqf_part().degree()==32
    low=[-22687882213251266770522310326546470426851281062084451,
         122380636737834699790185390574016637356062321593172154098,
         -399796033930671950514245454107113633113568031085708273372189,
         713900014264419429821544204378497334713412475298546372453526462,
         -563282457169783922762964133877911267782087018593731540012227855855,
         93080031372546851882100025944693191804860628395606891066016050053526]
    h=s.Poly.from_list(s.Poly(M,x).all_coeffs()[:22]+[v for c in low for v in (c,0)][:-1],gens=x)
    assert h.degree()==32 and h.count_roots(-355,355)==32 and h.eval(355)!=0
    def avg(L,R,n):
        return [F(a+b,2) for a,b in zip(newton(L,n),newton(R,n))]
    def first(A,B):
        return next(i for i,(a,b) in enumerate(zip(A,B)) if a!=b)
    assert first(avg(P,Q,28),newton(h,28))==22
    target=avg(p,q,391)
    assert first(target,newton(compose(h),308))==308
    print("Formal arithmetic midpoint 12 real of 32 and 168 real of 448.")
    print("Alternative equal-weight real lists match mixture through 21 and 307.")
    # Upper bound. Fixed polynomial r has increasing positive factors on [a,infinity).
    # Each target square sum is <1. Its weighted first moment forces a point > threshold.
    factors=[-35119,-33691,-28752,-23915,-17775,-10887,-4233,4081,10743,17677,23845,28730,33680]
    z0=s.Rational(1998728,10**6)
    B=s.Poly(200*C,x)
    a=B.eval(z0)
    D=B.diff().eval(z0)
    DD=B.diff().diff().eval(z0)
    assert all(B.diff((x,k)).eval(z0)>0 for k in range(1,15))
    assert 100*a>max(factors)
    ys=[2*t-355 for t in U+V]
    r=s.Poly(s.prod(100*x-k for k in factors),x)
    weights=[r.eval(v)**2/r.eval(a)**2/2 for v in ys]
    s0=sum(weights)
    s1=sum(w*(v-a) for w,v in zip(weights,ys))
    assert 0<s0<1 and s1>0
    print("Integer mixture impossible through 27. Square sum and shifted sum",float(s0),float(s1))
    # Direct evaluation using all exact power sums of the nested target.
    H=r.compose(B)*((B-a).exquo(s.Poly(x-z0,x)))
    assert H.degree()==195 and H.eval(z0)==r.eval(a)*D
    g=H*H
    t0=evaluate(g,target)/H.eval(z0)**2
    t1=evaluate(g*s.Poly(x-z0,x),target)/H.eval(z0)**2
    assert t0==s0+s1*DD/D**2 and t1==s1/D
    assert 0<t0<1 and t1>0
    print("Direct mixture impossible through 391. Square sum and shifted sum",float(t0),float(t1))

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
    for _ in range(14):
        E,H = fields[-1]
        fields.append((curl(H),-curl(E)))

    def derivative(k,radial=False):
        def product(v,w):
            return pos.dot(v)*pos.dot(w) if radial else v.dot(w)/2
        return sum(comb(k,j)*sum(product(v,w) for v,w in
                   zip(fields[j],fields[k-j])) for j in range(k+1))

    U = integrate(derivative(0))
    raw = integrate(r2**7*derivative(14))/(87178291200*U)
    term2 = integrate(derivative(2,True))/(3*U)
    term4 = integrate(r2*derivative(4,True))/(30*U)
    term6 = integrate(r2**2*derivative(6,True))/(840*U)
    term8 = integrate(r2**3*derivative(8,True))/(45360*U)
    term10 = integrate(r2**4*derivative(10,True))/(3991680*U)
    term12 = integrate(r2**5*derivative(12,True))/(518918400*U)
    total = raw+term2+term4+term6+term8+term10+term12
    assert U>0 and total==1
    print(label,"raw, R2, R4, R6, R8, R10, R12, total",raw,term2,term4,term6,term8,term10,term12,total)
    return raw,term2,term4,term6,term8,term10,term12



def fields():
    b,c,t = s.symbols("b c t", real=True)
    assert s.diff((b**2+c**2*(t+x)**2)**7,t,14)==87178291200*c**14
    v = s.Matrix([-y,x,0])
    zero = s.zeros(3,1)
    field("swirl",v,zero)
    field("z times swirl",z*v,zero)
    field("curl of swirl",curl(v),zero)
    out = field("outward",v,curl(r2*v))
    inc = field("reversed",v,-curl(r2*v))
    assert out==inc

def successors():
    options=[]
    for shift in range(1,355):
        a=Counter(U)+Counter(v+shift for v in V)
        b=Counter(V)+Counter(u+shift for u in U)
        u,v=sorted((a-b).elements()),sorted((b-a).elements())
        if len(u)==len(set(u))==len(set(v))==len(v):
            options.append((len(u),shift,u,v))
    n,shift,u,v=min(options)
    assert (n,shift)==(52,150) and v==[505-t for t in reversed(u)]
    assert powers(u,14)==powers(v,14) and powers(v,15)[15]-powers(u,15)[15]==15*150*gap
    print("Next integer lists",u,v,"gap",15*150*gap)
    g=s.expand(2*s.chebyshevt(15,x/2))
    assert all(s.Poly(g-k,x).count_roots(-2,2)==15 for k in (-1,1))
    assert mixture(g+1,g-1,15,15)==(2,1)
    print("Next continuous gap 30")


if __name__=="__main__":
    print("SymPy",s.__version__)
    clocks()
    nested()
    successors()
    fields()
    assert len(records)==2332
    if "--ages" in sys.argv:
        with open("Sixteenth-Ages.csv","x",encoding="utf8",newline="") as stream:
            writer=csv.writer(stream)
            writer.writerow(["family","side","age_rank","lower_ticks","upper_ticks"])
            writer.writerows(records)
    print("All tests passed")
