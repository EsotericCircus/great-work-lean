"""Nineteenth rung. Standalone Python 3.12 with SymPy, mpmath and NumPy. Run without -O.
All root enclosures and timing comparisons use rational numbers.
"""
from functools import lru_cache
from collections import Counter
from math import comb,lcm
import csv
import sys
from fractions import Fraction as F
import sympy as s

if not __debug__:
    raise RuntimeError("Enable assertions")
x,y,z=xyz=s.symbols("x y z",real=True)
pos=s.Matrix(xyz)
r2=x*x+y*y+z*z

A=(1,12,30,33,48,50,63,66,76,80,83,85,91,101,130,132,134,137,141,142,144,149,153,159,181,189,195,206,207,211,212,214,223,224,227,231,242,243,245,259,260,264,268,270,278,279,281,285,289,290,306,310,313,318,323,325,326,330,335,338,342,343,348,360,368,379,383,384,389,390,394,396,400,405,407,409,412,417,419,425,447,448,450,454,457,458,461,462,464,466,473,483,490,499,507,509,511,515,520,524,525,532,536,537,541,548,554,556,561,565,572,573,577,582,586,588,590,593,605,607,625,635,636,638,640,643,647,650,655,666,672,688,703,705,708,713,714,716,718,733,746,749,766,767,774,778,784,787,817,819)
B=tuple(823-t for t in reversed(A))
G=704209305923484341316440281841664000000
N=10**170
def poly(T):
    return s.Poly.from_list([1],gens=x) if not T else s.Poly(s.prod(x+823-2*t for t in T),x)
P=poly(A).as_expr()
Q=P.subs(x,-x)
M=(P+Q)/2
C=s.expand(2*s.chebyshevt(17,x/2))


def coefficients():
    # First 579 coefficients of the reciprocal, with integer rows.
    # D(z)=z^17 C(1/z) is a polynomial in z^2.
    D=[int(s.Poly(C,x).nth(17-2*i)) for i in range(9)]
    K=578
    power=[1]
    a=[int(t) for t in s.Poly(P,x).all_coeffs()]
    assert s.degree(P-Q,x)==133 and s.Poly(P-Q,x).LC()*17==2**17*G
    assert all(sum(v**j for v in B)==sum(v**j for v in A) for j in range(17))
    assert sum(v**17 for v in B)-sum(v**17 for v in A)==G
    c=[0]*(K+1)
    for m in range(151):
        i=150-m
        for j,t in enumerate(power):
            k=17*i+2*j
            if k>K:break
            c[k]+=a[i]*t*450**(k//17-i)
        nxt=[0]*min(K//2+1,len(power)+8)
        for j,t in enumerate(power):
            for k,d in enumerate(D):
                if j+k<len(nxt):nxt[j+k]+=t*d
        power=nxt
    assert c[0]==1 and next(i for i in range(1,K+1,2) if c[i])==289
    def newton(r):
        # Entry j stores 450^floor(j/17) times the unnormalized power sum.
        out=[2550]
        for j in range(1,K+1):
            out.append(-j*r[j]-sum(r[k]*out[j-k]*(450 if k%17>j%17 else 1)
                                     for k in range(1,j)))
        return out
    u,v,w=[newton(row) for row in (c,[(-1)**k*t for k,t in enumerate(c)],
                                  [0 if k%2 else t for k,t in enumerate(c)])]
    assert u[:289]==v[:289] and all(2*w[j]==u[j]+v[j] for j in range(578))
    assert u[-1]+v[-1]!=2*w[-1]
    gap=F(v[289]-u[289],2550*450**17)
    assert gap==F(G,150*225**17)
    print("Direct first 289. Mean gap",gap,float(gap),"midpoint excess at 578",float(F(u[-1]+v[-1]-2*w[-1],5100*450**34)))
    def harmonic(Y):
        out=[0]*18
        for t in Y:
            a=2*t-823
            b,c=2,a
            for j in range(18):
                out[j]+=b
                b,c=c,a*c-450**2*b
        return out
    R,S=map(harmonic,(A,B))
    assert R[:17]==S[:17] and -R[17]==S[17]==G*2**16
    print("Folded means",float(-gap/2),float(gap/2),"jitter limits",float(F(1,450*2*289)),float(gap/(4*289**2)))
    assert s.degree(C-1,x)==17 and s.degree((C-1)-(C+1),x)==0
    # Reversed and shared comparisons using leading coefficient differences.
    assert s.degree(P-Q,x)+16*150==2533
    leading=17*int(s.Poly(P-Q,x).LC())
    assert F(17*leading,2550*450**17)==gap
    boxes=s.Poly(M,x).intervals()
    assert len(boxes)==80 and all(m==1 and -900<a<=b<900 for (a,b),m in boxes)
    print("Midpoint real roots",len(boxes),"direct",17*len(boxes))
    print("Controls first 17 and 2550. Shared midpoint first excess at 5100.")
    return gap

def next_pair():
    # Search shifts yielding two simple, disjoint equal-cardinality lists.
    out=[]
    for h in range(1,823):
        d=Counter(A)+Counter(t+h for t in B)
        e=Counter(B)+Counter(t+h for t in A)
        u,v=d-e,e-d
        if max(u.values())==max(v.values())==1:
            out.append((len(u),h,tuple(sorted(u)),tuple(sorted(v))))
    n,h,u,v=min(out)
    assert all(sum(t**j for t in u)==sum(t**j for t in v) for j in range(18))
    assert sum(t**18 for t in u)-sum(t**18 for t in v)==18*h*G
    print("Next",n,"shift",h,"gap",18*h*G,"order forecast",18*18)
    print("Next A",u)
    print("Next B",v)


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
    for _ in range(17):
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
    raw = integral(derivative(17),17)/355687428096000
    terms = [integral(derivative(j,True),j-2)/d for j,d in [(1,2),(3,8),(5,144),(7,5760),(9,403200),(11,43545600),(13,6706022400),(15,1394852659200)]]
    assert U>0 and abs(F)<=U and raw+sum(terms)==F
    print(label,"raw, eight corrections and F in units of pi:",
          [s.simplify(z/s.pi) for z in (raw,*terms,F)])
    return raw,*terms,F


def fields():
    v = s.Matrix([-y,x,0])
    out=field("Outward",v,curl(r2*v))
    inc=field("Reversed",v,-curl(r2*v))
    assert out[-1]>0 and all(a==-b for a,b in zip(out,inc))
    assert field("Balanced",v,curl(v))[-1]==0
    assert field("Pure electric",v,s.zeros(3,1))==(0,)*10


def reflect(T):
    return [(-b,-a) for a,b in reversed(T)]

def validate(T,n):
    assert len(T)==n and all(-2*N<a<=b<2*N and b-a<=4 for a,b in T)
    assert all(a[1]<b[0] for a,b in zip(T,T[1:]))

def inverse(y,d):
    import mpmath as mp
    def ev(z):
        u,v=2,z
        for _ in range(16):
            u,v=v,z*v-N*N*u
        return d*v-y*N**17
    with mp.workdps(197):
        theta=mp.acos(mp.mpf(y)/(2*d))
        T=[]
        for i in range(17):
            m=int(2*N*mp.cos((theta+2*i*mp.pi)/17))
            assert ev(m-2)*ev(m+2)<0
            T.append((m-2,m+2))
    T.sort()
    validate(T,17)
    return T

def separate(L,R=None):
    # R omitted means compare with reflection, collapsing symmetric sums.
    import heapq
    def row(i):
        a,b=L[i]
        if R is None:
            for j in range(i,len(L)):
                c,d=L[j]
                yield a+c,b+d,i,j
        else:
            for j in range(len(R)-1,-1,-1):
                c,d=R[j]
                yield a-d,b-c,i,j
    prev=None
    low=high=8*N
    count=0
    for v in heapq.merge(*(row(i) for i in range(len(L)))):
        assert v[0]>0 or v[1]<0
        if prev:
            assert v[0]>prev[1],(prev,v)
            low=min(low,v[0]-prev[1])
            if v[1]-prev[0]<high:
                if R is None:
                    ok=len(set(prev[2:]+v[2:]))>=3 and len(set(prev[2:]))+len(set(v[2:]))==len(set(prev[2:]+v[2:]))
                else:
                    ok=prev[2]!=v[2] and prev[3]!=v[3]
                if ok:
                    high=v[1]-prev[0]
                    witness=(prev[2:],v[2:])
        prev=v
        count+=1
    assert count==(len(L)*(len(L)+1)//2 if R is None else len(L)*len(R))
    print("Separated",count,"threshold times 4N",low,high,"about",float(F(low,4*N)),witness,flush=True)
    assert 0<=high-low<=16


scale=10**356
def control_boxes(seq,levels):
    from decimal import Decimal,localcontext
    roots=[2*t-823 for t in seq]
    pos=roots
    edges=[-823]+[(a+b)//2 for a,b in zip(pos,pos[1:])]+[823]
    def ev(v):
        ans=1
        for r in roots:
            ans*=450*v-N*r
        return ans
    for i,v in enumerate(edges):
        val=1
        for r in roots:
            val*=v-r
        assert (-1)**i*val>2*scale
    out=[]
    factor=scale*N**149
    with localcontext() as ctx:
        ctx.prec=205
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
                    if v==w or abs(v-w)<Decimal("1e-185"):
                        v=w
                        break
                    v=w
                m=int(v*N/450)
                # All final tests below use integers, regardless of the decimal guess.
                a,b=m-2,m+2
                assert edges[i]*N<450*a<450*b<edges[i+1]*N
                left,right=sorted((ev(a),ev(b)))
                assert left<lo*factor<=hi*factor<right
                out.append((a,b))
    out.sort()
    T=out
    validate(T,2550)
    return T



def enclosures():
    U=sorted(w for a in A for w in inverse(2*a-823,450))
    V=reflect(U)
    validate(U,2550)
    validate(V,2550)
    print("Direct",flush=True)
    separate(U)
    plus,minus=inverse(1,1),inverse(-1,1)
    assert plus==reflect(minus)
    L=control_boxes(A,plus)
    R=control_boxes(A,minus)
    print("Reversed",flush=True)
    separate(L,reflect(R))
    print("Shared",flush=True)
    separate(L,R)
    return (U,V,L,reflect(R),R)


def witness():
    # All nodes scaled by K. Hold 56 positive ages fixed and solve 19 squared coordinates.
    K=10**12
    anchors=[2958963125943,9951075388174,9970285564102,19076613534316,26870951629455,39847420847194,54901913667556,67145972905487,78206741413970,88731846853614,95813631343360,104468564101344,108477632054021,118600182617515,131257860130401,138838580849490,145350841512266,153557727208437,166547581251863,172108478600287,188987822650172,197239862925767,203649490187330,216997323590954,228477539171169,238972043370545,245963180800531,250004588592799,254367498129313,259075538940167,264389608618702,277269373880119,281764375379842,293202467289895,303553349855764,319651294357093,333950547349430,341640347720482,346233991887639,354586420558352,359758358343056,363991774385334,369822672775229,381410158231569,388803361221316,399557315707922,424619910438852,449586860405278,456283807756453,459926286100426,463176936159653,468122420258077,479517992183666,503216980931578,530312619407070,551368694985879,555624216897657,558368686026825,559661298520774,564525008451837,580698200190164,622407112418847,640257694108030,642872664356803,642932118846888,642969965385077,688448698675349,705697795196220,706288996013690,706684159854749,737041140976149,754041467646342,754042067646342,804332921922644,819080454439702]
    unknown={5,13,21,28,35,43,46,50,53,55,60,61,62,66,69,70,72,73,74}
    centers=[n for i,n in enumerate(anchors) if i in unknown]
    fixed=[n for i,n in enumerate(anchors) if i not in unknown]
    ys=[(2*t-823)*K for t in A+B if t>411]
    sums=[F(sum(y**(2*j) for y in ys),2)-sum(n**(2*j) for n in fixed) for j in range(20)]
    coeff=[F(1)]
    for j in range(1,20):
        coeff.append(-sum(coeff[j-k]*sums[k] for k in range(1,j+1))/j)
    def value(n):
        v=coeff[0]
        for a in coeff[1:]:
            v=v*n*n+a
        return v
    eps=10**8
    assert len(fixed)==56 and len(centers)==19 and sums[0]==19
    assert all(0<n-eps<n+eps<823*K for n in centers)
    assert all(n==m or abs(n-m)>2*eps for n in centers for m in anchors)
    assert all(value(n-eps)*value(n+eps)<0 for n in centers)
    print("19 squared roots bracketed, plus 56 fixed. Real witnesses match through 39 and 679")


def cert():
    factors=[-819093, -804341, -751872, -707264, -643537, -563354, -474643, -376536, -276297, -169228, -54369, 54369, 169228, 276297, 376536, 474643, 563354, 643537, 707264, 751872, 804341]
    r=s.Poly(s.prod(1000*x-j for j in factors),x)
    H=s.Poly(450*C,x)
    z0=s.Rational(1999368352,10**9)
    a=H.eval(z0)
    d=H.diff().eval(z0)
    dd=H.diff().diff().eval(z0)
    assert 1000*a>max(factors) and all(H.diff((x,k)).eval(z0)>0 for k in range(1,18))
    ys=[2*t-823 for t in A+B]
    w=[r.eval(v)**2/r.eval(a)**2/2 for v in ys]
    s0=sum(w)
    s1=sum(t*(v-a) for v,t in zip(ys,w))
    t0=s0+s1*dd/d**2
    t1=s1/d
    print("Upper",float(a),float(s0),float(s1),float(t0),float(t1))
    assert 0<s0<1 and s1>0 and 0<t0<1 and t1>0


def clocks():
    import numpy as np
    def hist(T,m):
        return Counter(t%m for t in T)
    blind=[i for i in range(2,823) if hist(A,i)==hist(B,i)]
    diff=Counter(t-u for t in A for u in B)
    best=max(diff.values())
    print("blind",blind,"line",best,[t for t in diff if diff[t]==best])
    def stats(m):
        a,b=hist(A,m),hist(B,m)
        if len(a)==len(b)==150:
            counts=hist(diff.elements(),m)
            k=max(counts.values())
            return len(a),len(b),counts[0],k,sorted(t for t in counts if counts[t]==k)
        v=[sum((a&Counter({(t+i)%m:n for t,n in b.items()})).values()) for i in range(m)]
        return len(a),len(b),v[0],max(v),[i for i,u in enumerate(v) if u==max(v)]
    found={}
    for j in blind:
        for i in blind:
            if i>=j:break
            m=lcm(i,j)
            if m<150:continue
            a,b=hist(A,m),hist(B,m)
            if any(t in b for t in a):continue
            s0=stats(m)
            if s0[3]==best:found.setdefault('optimal',(i,j,m))
            if len(a)==len(b)==150:found.setdefault('injective',(i,j,m))
            if s0[3]==best and len(a)==len(b)==150:found.setdefault('both',(i,j,m))
        if len(found)==3:break
    assert best==72 and found['both']==(29,30,870)
    assert stats(870)==(150,150,0,72,[843])
    print('best pairs',found)
    print('joint',[(m,stats(m)) for m in (418,437,552,*set(q[2] for q in found.values()))])
    for m in sorted({437,552,*[q[2] for q in found.values()]}):
        H=np.zeros((m,m),dtype=np.int64)
        for h,t in enumerate(A):
            w=(np.delete(A,h)-t)%m
            np.add.at(H,(w[:,None],w[None,:]),1)
            np.add.at(H,(w,w),-1)
        assert H.sum()==150*149*148
        J=H[np.ix_((-np.arange(m))%m,(-np.arange(m))%m)]
        pair=H.sum(axis=1)//148
        assert np.array_equal(pair,pair[(-np.arange(m))%m])
        v=np.argwhere((H==1)&(J==0))
        if not len(v):
            print("period",m,"accuracy",1-F(stats(m)[2],300),F(1,2),
                  1-F(int(np.minimum(H,J).sum()),2*150*149*148),"no unique triangle")
            continue
        j,i=min((j,i) for i,j in v if 0<i<j)
        if m==870:
            assert (i,j)==(6,19) and 1-F(int(np.minimum(H,J).sum()),2*150*149*148)==F(321563,551300)
        print("period",m,"accuracy",1-F(stats(m)[2],300),F(1,2),
              1-F(int(np.minimum(H,J).sum()),2*150*149*148),
              'triangle',i,j,[t for t in A if (t+i)%m in hist(A,m) and (t+j)%m in hist(A,m)],
              'pairs',pair[i],pair[j-i],pair[j])


def run():
    coefficients()
    witness()
    cert()
    clocks()
    next_pair()
    fields()
    T=enclosures()
    if "--ages" in sys.argv:
        with open("Nineteenth-Ages.csv","x",encoding="utf8",newline="") as f:
            w=csv.writer(f)
            w.writerow(["record","index","low","high"])
            def save(name,seq):
                def dec(v):
                    return f"{v//N}.{v%N:0170d}"
                for j,(a,b) in enumerate(seq):
                    w.writerow([name,j,dec(a),dec(b)])
            for name,seq in zip(("A","B"),(A,B)):
                save(name,[(t*N,t*N) for t in seq])
            for y in (1,-1):
                save("level"+str(y),[(a+3*N,b+3*N) for a,b in inverse(y,1)])
            for name,seq in zip(("directA","directB","Pplus","Qminus","Pminus"),T):
                save(name,[(a+3*N,b+3*N) for a,b in seq])

if __name__=="__main__":
    run()
