"""Fourteenth rung. Run Python 3.12 with SymPy, assertions enabled.
All histories are constructed here. No network access or private data required.
"""
from collections import Counter
from itertools import combinations,product,permutations
from math import comb,lcm,log2
import sympy as s
U=(1,12,25,66,91,130,174,213,238,279,292,303)
V=(4,6,31,58,105,117,187,199,246,273,298,300)
x,y,z=xyz=s.symbols('x y z',real=True)
r2=x*x+y*y+z*z
pos=s.Matrix(xyz)
def hist(X,m): return Counter(v%m for v in X)
def blind(m):return hist(U,m)==hist(V,m)
def perfect(m):return not hist(U,m)&hist(V,m)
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

P,Q=[s.prod(x+152-t for t in seq).expand() for seq in (U,V)]
C=s.expand(2*s.chebyshevt(12,x/2))
def mx(X,Y,m):
    a=hist(X,m)
    b=[(a&hist([v+d for v in Y],m)).total() for d in range(m)]
    return max(b),[i for i,v in enumerate(b) if v==max(b)]

if not __debug__:
    raise RuntimeError("Remove -O to enable checks")
gap=809283534716112648192000
D0=gap//12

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



def histories():
    assert Q-P==D0 and C==x**12-12*x**10+54*x**8-112*x**6+105*x**4-36*x**2+2
    assert all(tuple(304-t for t in reversed(X))==X for X in (U,V))
    assert powers(U,11)==powers(V,11)
    a,b=[powers([t-152 for t in X],12) for X in (U,V)]
    print("Centered sums",a,b)
    assert a[12]-b[12]==gap
    assert s.expand(sum((x+t)**12 for t in U)-sum((x+t)**12 for t in V))==gap
    for label,p,q,mean,delta in [("integer",P,Q,152,D0),("continuous",C-1,C+1,3,2)]:
        for f in (p,q,(p+q)/2):
            assert s.Poly(f,x).count_roots(-mean,mean)==12
        A,B,M=[root_sums(f,24) for f in (p,q,(p+q)/2)]
        assert A[:12]==B[:12] and A[12]-B[12]==12*delta
        assert [A[i]+B[i]-2*M[i] for i in range(25)]==[0]*24+[6*delta**2]
        print(label,"midpoint real count 12, normalized blend gap at 24",delta**2//4)
        # The statistic for unwrapped full timestamps, not clock residues.
        def weighted(coeffs,S):
            w=[s.S.One]+[s.S.Zero]*12
            for c in coeffs:
                w=[sum(comb(n,j)*w[n-j]*c**j*S[j]/12 for j in range(n+1)) for n in range(13)]
            return w[-1]
        for weights in [(1,-1),(2,-1,-1)]:
            test=weighted(weights,A)-weighted(weights,B)
            assert test==sum(v**12 for v in weights)*delta
            print(label,weights,"normalized contrast",test)
        a12,b12=[root_sums(f.subs(x,x-mean),12)[12] for f in (p,q)]
        assert a12-b12==12*delta and (a12-b12)*10**6<a12+b12
        print(label,"raw sums",a12,b12,"initial ppm",float(10**6*(a12-b12)/(a12+b12)))
    # The integer midpoint is even. Twelve integral roots require square constant.
    from math import isqrt
    k=int((P+Q).subs(x,0)/2)
    assert isqrt(k)**2<k<(isqrt(k)+1)**2
    print("Integer-road midpoint constant",k,"between squares of",isqrt(k),"and",isqrt(k)+1)


def clocks():
    modes=[m for m in range(2,304) if blind(m)]
    print("Individually blind periods",modes)
    pairs=[(a,b,lcm(a,b)) for a,b in combinations(modes,2) if mx(U,V,lcm(a,b))[0]<=2]
    print("Blind pairs giving overlap <= 2",pairs)
    assert min(pairs,key=lambda t:t[2])==(11,31,341)
    assert min((b,a) for a,b,m in pairs)==(23,19)
    assert max(Counter(a-b for a in U for b in V).values())==2
    assert min(m for m in range(1,304) if perfect(m))==37
    for m,bound in [(38,12),(63,6),(90,4),(119,3),(341,2),(437,2)]:
        a,b=hist(U,m),hist(V,m)
        assert mx(U,V,m)[0]==bound
        print("Cycle",m,"known origin",stats(a,b),"B",bound)
        for distinct in (False,True):
            rows=[stats(rel(U,m,k,distinct),rel(V,m,k,distinct)) for k in (2,3)]
            print("Distinct",distinct,"two, three",rows)
            if distinct and bound==2:
                assert rows[1][0]==1
        # Exhibits at sharp ambiguity boundaries for unordered records.
        shift=mx(U,V,m)[1][0]
        v=hist([t+shift for t in V],m)
        common=a&v
        for e in range((12-bound)//2+1):
            observed=common+Counter(sorted((a-common).elements())[:e])+Counter(sorted((v-common).elements())[:e])
            assert observed.total()==bound+2*e and (observed-a).total()==(observed-v).total()==e
        print("Example aligned overlap",shift,sorted(common.elements()),"ambiguous at",e,"substitutions",sorted(observed.elements()))
    assert hist(U,38)==hist([v+19 for v in V],38)
    for seq,n in [(U,2),(V,0)]:
        pair=rel(seq,63,2)
        assert all(pair[i,]>0 for i in (1,2,3))
        for j in range(63):
            h=hist([v+j for v in seq],63)
            assert all(sum(h[i]*h[(i+r)%63]*h[(i+3)%63] for i in range(63))==n for r in (1,2))
        print("Triple witnesses",[(a,b,c) for a,b,c in permutations(seq,3) if (b-a)%63==1 and (c-a)%63==3])
    assert not blind(10)


def boxes(f):
    result=[(a+3,b+3) for (a,b),mult in s.intervals(f,eps=s.Rational(1,10**31)) if mult==1]
    assert len(result)==12 and all(1<lo<=hi<5 for lo,hi in result)
    return result


def differences(A,B):
    # Enclose every cross difference in rational intervals, not float bins.
    ds=sorted((a-d,b-c,i,j) for i,(a,b) in enumerate(A) for j,(c,d) in enumerate(B))
    assert all(hi<0 or lo>0 for lo,hi,_,_ in ds)
    assert ds[-1][1]-ds[0][0]<8
    gaps=[(v[0]-u[1],v[1]-u[0],u[2:],v[2:]) for u,v in zip(ds,ds[1:])]
    lo,hi,I,J=min(gaps)
    assert lo>0 and hi-lo<s.Rational(1,10**28)
    print("Cross differences",len(ds),"minimum spacing",lo.evalf(19),hi.evalf(19),I,J)
    return lo,hi


def continuous():
    A,B=boxes(C-1),boxes(C+1)
    d,_=differences(A,B)
    # Independent worst-case matching by enumerating sorted subsets.
    # Embed intervals at fixed precision, rounding endpoints outward.
    scale=10**24
    AA,BB=[[(int(s.floor(a*scale)),int(s.ceiling(b*scale))) for a,b in X] for X in (A,B)]
    for k in [2,3]:
        low,high=10*scale,10*scale
        for T in combinations(AA,k):
            for S in combinations(BB,k):
                l=[a-d for (a,b),(c,d) in zip(T,S)]
                h=[b-c for (a,b),(c,d) in zip(T,S)]
                low=min(low,max(l)-min(h))
                high=min(high,max(h)-min(l))
        assert low>0 and high-low<20
        if k==2:
            assert low<=d*scale<=high
        print(k,"distinct, jitter threshold bracket",s.Rational(low,4*scale).evalf(22),s.Rational(high,4*scale).evalf(22))
    for q in (1,2,3,4,8,10,16,32,64,128,256,512,1024):
        def quantize(X):
            result=[]
            for lo,hi in X:
                v=int(s.floor(q*lo+s.Rational(1,2)))
                assert v-s.Rational(1,2)<q*lo<=q*hi<v+s.Rational(1,2)
                result.append(v)
            return result
        a,b=quantize(A),quantize(B)
        score=stats(Counter(a),Counter(b))[0]
        overlap=max((Counter(a)&Counter(t+j for t in b)).total() for j in {u-v for u in a for v in b})
        print("Bins",q,"known accuracy",score,"hidden shift B",overlap)
        if q==1:
            assert a==b==[1,1,1,2,2,3,3,4,4,5,5,5]
        if q in (256,512,1024):
            assert overlap==(2 if q==512 else 1)


def nested():
    # Independent 12 x 12 construction inspired by the Universal Ladder notes.
    # Inner equation C(x)=(t-152)/100. Outer polynomial has roots t-152.
    poly=[]
    for seq,f in [(U,P),(V,Q)]:
        assert max(abs(t-152) for t in seq)<200
        age_intervals=sorted(iv for t in seq for iv in boxes(100*C-(t-152)))
        assert len(age_intervals)==144
        assert all(a[1]<b[0] for a,b in zip(age_intervals,age_intervals[1:]))
        poly.append((s.Poly(f.subs(x,100*C),x).monic().as_expr(),age_intervals))
    (p,A),(q,B)=poly
    diff=s.Rational(D0,100**12)
    assert s.expand(q-p)==diff
    a,b=root_sums(p,144),root_sums(q,144)
    assert a[:144]==b[:144] and a[144]-b[144]==144*diff
    print("Nested 144 real ages per side, normalized gap at order 144",diff,float(diff))
    lo,hi=differences(A,B)
    print("Nested two-event jitter bound", (lo/4).evalf(18),(hi/4).evalf(18))
    # For each relative shift count the smaller multiplicity of each matched bin.
    for q in [1,2,4,16,32,64,256,512,1024,4096,65536,10**6,10**7]:
        counts=[]
        for X in (A,B):
            h=Counter()
            for l,r in X:
                k=int(s.floor(l*q+s.Rational(1,2)))
                assert k-s.Rational(1,2)<l*q<=r*q<k+s.Rational(1,2)
                h[k]+=1
            counts.append(h)
        a,b=counts
        align=Counter()
        for u in a:
            for v in b:
                align[u-v]+=min(a[u],b[v])
        print("Nested bins",q,"known accuracy",stats(a,b)[0],"B",max(align.values()))
        if q==1:
            assert a==b
        if q==10**7:
            assert max(align.values())==1


def successors():
    a=Counter(U)+Counter(v+27 for v in V)
    b=Counter(V)+Counter(u+27 for u in U)
    A,B=[sorted(t.elements()) for t in (a-b,b-a)]
    assert len(A)==len(set(A))==20 and B==[331-v for v in reversed(A)]
    assert powers(A,12)==powers(B,12) and powers(B,13)[-1]-powers(A,13)[-1]==13*27*gap
    print("Next integer lists",A,B,"B minus A gap",13*27*gap)
    g=s.expand(2*s.chebyshevt(13,x/2))
    assert all(s.Poly(g-k,x).count_roots(-2,2)==13 for k in (-1,1))
    a,b=[root_sums(g.subs(x,x-3)-k,13) for k in (1,-1)]
    assert a[:13]==b[:13] and a[13]-b[13]==26
    print("Continuous successor gap",a[13]-b[13])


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
    for _ in range(12):
        E,H = fields[-1]
        fields.append((curl(H),-curl(E)))

    def derivative(k,radial=False):
        def product(v,w):
            return pos.dot(v)*pos.dot(w) if radial else v.dot(w)/2
        return sum(comb(k,j)*sum(product(v,w) for v,w in
                   zip(fields[j],fields[k-j])) for j in range(k+1))

    U = integrate(derivative(0))
    raw = integrate(r2**6*derivative(12))/(479001600*U)
    term2 = integrate(derivative(2,True))/(3*U)
    term4 = integrate(r2*derivative(4,True))/(30*U)
    term6 = integrate(r2**2*derivative(6,True))/(840*U)
    term8 = integrate(r2**3*derivative(8,True))/(45360*U)
    term10 = integrate(r2**4*derivative(10,True))/(3991680*U)
    total = raw+term2+term4+term6+term8+term10
    assert U>0 and total==1
    print(label,"raw, R2, R4, R6, R8, R10, total",raw,term2,term4,term6,term8,term10,total)
    return raw,term2,term4,term6,term8,term10


if __name__=="__main__":
    print("SymPy",s.__version__)
    histories()
    clocks()
    continuous()
    nested()
    successors()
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
