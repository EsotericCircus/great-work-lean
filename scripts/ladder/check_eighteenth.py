"""Eighteenth rung. Standalone Python 3.12 and SymPy. Run without -O.
All root enclosures and timing comparisons use rational numbers.
"""
from functools import lru_cache
from collections import Counter
from itertools import permutations, product
from math import comb,log2,isqrt,lcm
import csv
import sys
from fractions import Fraction as F
import sympy as s

if not __debug__:
    raise RuntimeError("Enable assertions")
x,y,z=xyz=s.symbols("x y z",real=True)
pos=s.Matrix(xyz)
r2=x*x+y*y+z*z

U=(1,12,30,33,48,50,63,66,76,80,83,85,91,101,130,132,134,137,141,142,144,149,153,159,181,189,195,206,207,211,212,214,223,224,227,231,242,243,245,259,260,264,268,270,279,281,285,289,290,304,306,307,318,322,325,326,335,337,338,342,343,354,360,368,390,396,400,405,407,408,412,415,417,419,448,458,464,466,469,473,483,486,499,501,516,519,537,548)
V=(4,6,36,39,45,49,56,57,74,77,90,105,107,109,110,115,118,120,135,151,157,168,173,176,180,183,185,187,188,198,216,218,230,233,235,237,241,246,250,251,258,262,267,269,280,282,287,291,298,299,303,308,312,314,316,319,331,333,351,361,362,364,366,369,373,376,381,392,398,414,429,431,434,439,440,442,444,459,472,475,492,493,500,504,510,513,543,545)
G=151182762113242666663039991808000000
P,Q=[s.prod(x+549-2*t for t in seq).expand() for seq in (U,V)]
C=s.expand(2*s.chebyshevt(16,x/2))
M=(P+Q)/2
N=10**104
records=[]

def record(family,side,intervals):
    """All exported enclosures are for positive ages in ticks."""
    def fmt(v):
        return f"{v//N}.{v%N:0104d}"
    for i,(l,h) in enumerate(intervals,1):
        assert 0<=l<=h and h-l<10000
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


def reflect(T):
    return [(-b,-a) for a,b in reversed(T)]


def validate(T,n):
    assert len(T)==n and T==reflect(T)
    assert all(-2*N<a<=b<2*N and b-a<10000 for a,b in T)
    assert all(a[1]<b[0] for a,b in zip(T,T[1:]))


def inverse(y,d):
    """All C16 preimages by four integer square-root bounds."""
    T=[(y*N//d,-((-y*N)//d))]
    for _ in range(4):
        Z=sorted((isqrt((2*N+a)*N),isqrt((2*N+b)*N)+1) for a,b in T)
        T=reflect(Z)+Z
    validate(T,16)
    return T


def distinct(L,R):
    # Stream the cross-differences in increasing order, one row per heap entry.
    import heapq
    def row(i):
        a,b=L[i]
        for j in range(len(R)-1,-1,-1):
            c,d=R[j]
            yield a-d,b-c,i,j
    low=[8*N]*2
    high=[8*N]*2
    pair=[[],[]]
    prev=prev2=None
    count=0
    for v in heapq.merge(*(row(i) for i in range(len(L)))):
        assert v[0]>0 or v[1]<0
        if prev:
            assert v[0]>prev[1],(prev,v)
            for k,w in enumerate((prev,prev2)):
                if w is None:
                    continue
                gap=v[0]-w[1]
                if gap<low[k]:
                    low[k]=gap
                if v[1]-w[0]<high[k]:
                    r=[w,v] if k==0 else [w,prev,v]
                    if len({t[2] for t in r})==len({t[3] for t in r})==k+2:
                        high[k]=v[1]-w[0]
                        pair[k]=[t[2:] for t in r]
        prev2,prev=prev,v
        count+=1
    if any(b-a>=50000 for a,b in zip(low,high)):
        # Adjacent candidates may repeat an index. For tighter lower bounds,
        # enumerate all disjoint matches still capable of beating the witness.
        from collections import deque
        recent=deque()
        low=[8*N,8*N]
        for v in heapq.merge(*(row(i) for i in range(len(L)))):
            while recent and v[0]-recent[0][1]>max(high):
                recent.popleft()
            for i,w in enumerate(recent):
                if w[2]==v[2] or w[3]==v[3]:
                    continue
                for k in (0,1):
                    if v[0]-w[1]>high[k]:
                        continue
                    r=[w,v]
                    if k==1:
                        mid=next((t for j,t in enumerate(recent) if j>i
                                  and t[2] not in (w[2],v[2]) and t[3] not in (w[3],v[3])),None)
                        if mid is None:
                            continue
                        r.insert(1,mid)
                    low[k]=min(low[k],v[0]-w[1])
                    if v[1]-w[0]<high[k]:
                        high[k]=v[1]-w[0]
                        pair[k]=[t[2:] for t in r]
            recent.append(v)
    print("Separated cross-differences",count)
    assert count==len(L)*len(R)
    for i,(a,b) in enumerate(zip(low,high)):
        print(" k",i+2,"threshold times 4N",a,b,"about",float(F(a,4*N)),pair[i])
        assert 0<=b-a<50000


def compose(p):
    return s.Poly(p,x).compose(s.Poly(300*C,x)).monic().as_expr()


def direct():
    U0,V0=[sorted(w for v in T for w in inverse(2*v-549,300)) for T in [U,V]]
    validate(U0,1408)
    validate(V0,1408)
    p,q=compose(P),compose(Q)
    delta,excess=mixture(q,p,256,1408)
    assert delta==F(G,88*150**16)
    print("Direct order 256. Gap",delta,float(delta),"formal midpoint excess at 512",float(excess))
    distinct(U0,V0)
    return U0,V0,p,q
scale=10**192
def control_boxes(seq,levels):
    from decimal import Decimal,localcontext
    # Positive branches suffice since the two degree-88 polynomials are even.
    roots=[2*t-549 for t in seq]
    pos=roots[44:]
    edges=[0]+[(a+b)//2 for a,b in zip(pos,pos[1:])]+[549]
    def ev(v):
        ans=1
        for r in roots:
            ans*=300*v-N*r
        return ans
    for i,v in enumerate(edges):
        val=1
        for r in roots:
            val*=v-r
        assert (-1)**i*val>2*scale
    out=[]
    factor=scale*N**87
    with localcontext() as ctx:
        ctx.prec=136
        for i,r in enumerate(pos):
            other=[Decimal(t) for t in roots if t!=r]
            for lo,hi in levels:
                target=Decimal((lo+hi)*scale)/(2*N)
                v=Decimal(r)
                for _ in range(80):
                    b=Decimal(1)
                    for t in other:
                        b*=v-t
                    w=Decimal(r)+target/b
                    if v==w or abs(v-w)<Decimal("1e-119"):
                        v=w
                        break
                    v=w
                m=int(v*N/300)
                # All final tests below use integers, regardless of the decimal guess.
                a,b=m-2,m+2
                assert edges[i]*N<300*a<300*b<edges[i+1]*N
                left,right=sorted((ev(a),ev(b)))
                assert left<lo*factor<=hi*factor<right
                out.append((a,b))
    out.sort()
    T=reflect(out)+out
    validate(T,1408)
    return T


def controls(plus,minus):
    a=control_boxes(U,plus)
    b=control_boxes(U,minus)
    c=control_boxes(V,minus)
    print("Reversed")
    distinct(a,c)
    print("Shared")
    distinct(a,b)
    return a,b,c

def witness():
    # All nodes scaled by K. Hold 29 positive ages fixed and solve 15 squared coordinates.
    K=10**12
    anchors=[5700693045190,8076885915734,15074001958286,22453895400881,36854161975583,54298322105856,63333043867354,69833815811146,83031701982214,91397493626612,97617255989837,104182078511692,110836162407598,114874314016571,120246515872972,138722181398812,172604642422406,182146390546557,188209302078142,192809491461533,198690199954037,209050849265159,224476039616312,251086173557200,277615723245709,282731257756228,285964673640468,287846214293628,293863557506809,302266319803383,347350904751281,366159560708700,368947472261258,369333206417169,369920854081482,413613622252664,432413091547949,432413359037170,432413361908777,462907613481823,480060395700829,480060465055109,530332197028739,545080624510128]
    unknown={0,6,10,15,17,20,22,24,27,29,30,32,39,42,43}
    centers=[n for i,n in enumerate(anchors) if i in unknown]
    fixed=[n for i,n in enumerate(anchors) if i not in unknown]
    ys=[(2*t-549)*K for t in U+V if t>274]
    sums=[F(sum(y**(2*j) for y in ys),2)-sum(n**(2*j) for n in fixed) for j in range(16)]
    coeff=[F(1)]
    for j in range(1,16):
        coeff.append(-sum(coeff[j-k]*sums[k] for k in range(1,j+1))/j)
    def value(n):
        v=coeff[0]
        for a in coeff[1:]:
            v=v*n*n+a
        return v
    eps=10**8
    assert len(fixed)==29 and len(centers)==15 and sums[0]==15
    assert all(0<n-eps<n+eps<549*K for n in centers)
    assert all(n==m or abs(n-m)>2*eps for n in centers for m in anchors)
    assert all(value(n-eps)*value(n+eps)<0 for n in centers)
    print("15 squared roots bracketed, plus 29 fixed. Real witnesses match through 31 and 511")

def cert(p,q):
    factors=[-545155,-530674,-479022,-436444,-375214,-299506,-221021,-133092,-45822,45822,133092,221021,299506,375214,436444,479022,530674]
    r=s.Poly(s.prod(1000*x-j for j in factors),x)
    H=s.Poly(300*C,x)
    z0=s.Rational(1999274696,10**9)
    a=H.eval(z0)
    d=H.diff().eval(z0)
    dd=H.diff().diff().eval(z0)
    assert 1000*a>max(factors) and all(H.diff((x,k)).eval(z0)>0 for k in range(1,17))
    ys=[2*t-549 for t in U+V]
    w=[r.eval(v)**2/r.eval(a)**2/2 for v in ys]
    s0=sum(w)
    s1=sum(t*(v-a) for v,t in zip(ys,w))
    t0=s0+s1*dd/d**2
    t1=s1/d
    print("Upper",float(a),float(s0),float(s1),float(t0),float(t1))
    assert 0<s0<1 and s1>0 and 0<t0<1 and t1>0

    h=r.compose(H)*((H-a).exquo(s.Poly(x-z0,x)))
    assert h.degree()==287 and h.eval(z0)==r.eval(a)*d
    powers=[F(u+v,2) for u,v in zip(newton(p,575),newton(q,575))]
    def value(t):
        return sum(c*powers[i] for (i,),c in t.terms())/h.eval(z0)**2
    square=h*h
    assert value(square)==t0 and value(square*s.Poly(x-z0,x))==t1
    print("Independent certificate match through 575")


def integer():
    for side,T in [("U",U),("V",V)]:
        assert list(T)==[549-t for t in reversed(T)]
        record("integer",side,[(t*N,t*N) for t in T])
        print("Integer",side,T,"p16",sum(t**16 for t in T))
    assert powers(U,15)==powers(V,15) and powers(U,16)[-1]-powers(V,16)[-1]==G
    assert P.subs(x,-x)==P and Q.subs(x,-x)==Q
    assert s.degree(P-Q,x)==72 and s.Poly(P-Q,x).LC()*16==-G*2**16
    assert mixture(Q,P,16,88)[0]==F(G*2**16,88)
    assert align(Counter(U),Counter(V))==39
    blind=[m for m in range(2,25) if hist(U,m)==hist(V,m)]
    pairs=[]
    for i in blind:
        for j in blind:
            if i>=j:continue
            m=lcm(i,j)
            a,b=hist(U,m),hist(V,m)
            if a&b:continue
            ov=max((a&hist(V,m,k)).total() for k in range(m))
            pairs.append((ov,j,i,m))
    print("Pair minimizing overlap then longest period",min(pairs))
    assert min(pairs)==(39,22,19,418)
    injective=[(h,j,i,m) for h,j,i,m in pairs if len(hist(U+V,m))==176]
    print("Minimum with individual ages unique too",min(injective))
    assert min(injective)==(39,24,23,552)
    for m in (418,437,552):
        a,b=hist(U,m),hist(V,m)
        ovs=[(a&hist(V,m,i)).total() for i in range(m)]
        gu,gv=[relative(T,m,2,True) for T in [U,V]]
        t,u=[relative(T,m,3,True) for T in [U,V]]
        pa,ta=accuracy(gu,gv)[0],accuracy(t,u)[0]
        rep=accuracy(relative(U,m,3,False),relative(V,m,3,False))[0]
        print("Cycle",m,"calibrated",accuracy(a,b)[0],"pairs, triples, triples with replacement",pa,ta,rep,"max",max(ovs),"shifts",[i for i,v in enumerate(ovs) if v==max(ovs)])
        if m==437:
            assert sorted((a&b).elements())==[36,49,63,76] and b[56]==2
            assert (pa,ta,max(ovs))==(F(2119,3828),F(69425,109736),40)
        elif m==552:
            assert not a&b and len(a)==len(b)==88
            assert (pa,ta,max(ovs))==(F(2153,3828),F(9052,13717),39)
            for h in gu,gv:
                assert [h[k,] for k in (44,96,140)]==[6,14,16]
            assert (t[44,140],u[44,140])==(1,0)
            print("Overlap at +27",sorted((a&hist(V,m,27)).elements()))


def phases(p,q):
    assert s.degree(p-q,x)==1152
    # Monic Chebyshev coefficients by eight repeated quadratic steps.
    t=s.Poly(x,x)
    for i in range(1,9):
        t=t*t-2
        if i==4:
            assert t.as_expr()==C
    assert t.as_expr()==s.expand(2*s.chebyshevt(256,x/2))
    coeff=t.all_coeffs()[::-1]
    scores=[]
    for seq,T in ((U,p),(V,q)):
        ps=newton(T,256)
        value=sum(int(v)*w for v,w in zip(coeff,ps))/1408
        vals=[F(2*a-549,300) for a in seq]
        for k in range(4,9):
            print("stage",k,"distinct",len(set(vals)),"mean",float(sum(vals)/88))
            if k<8:
                vals=[w*w-2 for w in vals]
        assert value==sum(vals)/88
        scores.append(value)
    d=F(G,88*150**16)
    assert scores[0]-scores[1]==d
    print("C256 scores",scores, "sufficient timing tolerance",float(d/(4*256**2)))


def rounded(label,L,R):
    def quantize(T,q):
        h=Counter()
        for a,b in T:
            j=(q*a+N//2)//N
            assert j*N-N//2<q*a<=q*b<j*N+N//2
            h[j]+=1
        return h
    for grid in [256,65536,10**6,10**8,10**10,10**12]:
        a,b=quantize(L,grid),quantize(R,grid)
        print(label,grid,"calibrated overlap", (a&b).total(),"translated",align(a,b))


def successors():
    sft=274
    a=Counter(U)+Counter(t+sft for t in V)
    b=Counter(V)+Counter(t+sft for t in U)
    A,B=sorted((a-b).elements()),sorted((b-a).elements())
    assert len(A)==len(set(A))==len(B)==len(set(B))==150
    assert A==[823-t for t in reversed(B)]
    assert powers(A,16)==powers(B,16)
    assert powers(B,17)[-1]-powers(A,17)[-1]==17*sft*G
    H=s.expand(2*s.chebyshevt(17,x/2))
    assert all(s.Poly(H-z,x).count_roots(-2,2)==17 for z in (1,-1))
    assert mixture(H+1,H-1,17,17)==(2,1)
    print("Next integer lists",A,B,"gap",17*sft*G,"continuous gap 34")


def experiment():
    integer()
    plus,minus=[inverse(t,1) for t in (1,-1)]
    assert mixture(C+1,C-1,16,16)==(2,1)
    print("Continuous 16 positive roots per side")
    distinct(plus,minus)
    L,R,p,q=direct()
    phases(p,q)
    assert sum(n for _,n in s.intervals(M))==len(s.intervals(M,inf=-549,sup=549))==48
    print("Formal midpoint 48 of 88 and 768 of 1408 real")
    witness()
    cert(p,q)
    a,b,c=controls(plus,minus)
    # Reverse and shared orders from leading coefficients, no ill-conditioned root sums.
    assert 88*16-(15*88+s.degree(P-Q,x))==16
    assert 16*16*(-s.Poly(P-Q,x).LC())==G*16*2**16
    assert s.Poly(C,x).count_roots(-2,2)==16
    for key,T in (("plus",plus),("minus",minus),("directU",L),("directV",R),("Pplus",a),("Pminus",b),("Qminus",c)):
        record("simple" if len(T)==16 else "nested",key,[(3*N+l,3*N+h) for l,h in T])
    assert len(records)==7248
    successors()
    for label,X,Y in (("direct",L,R),("reversed",a,c),("shared",a,b)):
        rounded(label,X,Y)
    if "--ages" in sys.argv:
        with open("Eighteenth-Ages.csv","x",encoding="utf8",newline="") as out:
            writer=csv.writer(out)
            writer.writerow(["family","side","age_rank","lower_ticks","upper_ticks"])
            writer.writerows(records)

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
    for _ in range(16):
        E,H = fields[-1]
        fields.append((curl(H),-curl(E)))

    def derivative(k,radial=False):
        def product(v,w):
            return pos.dot(v)*pos.dot(w) if radial else v.dot(w)/2
        return sum(comb(k,j)*sum(product(v,w) for v,w in
                   zip(fields[j],fields[k-j])) for j in range(k+1))

    U = integrate(derivative(0))
    raw = integrate(r2**8*derivative(16))/(20922789888000*U)
    term2 = integrate(derivative(2,True))/(3*U)
    term4 = integrate(r2*derivative(4,True))/(30*U)
    term6 = integrate(r2**2*derivative(6,True))/(840*U)
    term8 = integrate(r2**3*derivative(8,True))/(45360*U)
    term10 = integrate(r2**4*derivative(10,True))/(3991680*U)
    term12 = integrate(r2**5*derivative(12,True))/(518918400*U)
    term14 = integrate(r2**6*derivative(14,True))/(93405312000*U)
    total = raw+term2+term4+term6+term8+term10+term12+term14
    assert U>0 and total==1
    print(label,"raw, R2, R4, R6, R8, R10, R12, R14, total",raw,term2,term4,term6,term8,term10,term12,term14,total)
    return raw,term2,term4,term6,term8,term10,term12,term14



def fields():
    b,c,t = s.symbols("b c t", real=True)
    assert s.diff((b**2+c**2*(t+x)**2)**8,t,16)==20922789888000*c**16
    v = s.Matrix([-y,x,0])
    zero = s.zeros(3,1)
    field("swirl",v,zero)
    field("z times swirl",z*v,zero)
    field("curl of swirl",curl(v),zero)
    out = field("outward",v,curl(r2*v))
    inc = field("reversed",v,-curl(r2*v))
    assert out==inc

if __name__=="__main__":
    print("SymPy",s.__version__)
    experiment()
    fields()
    print("All tests passed")
