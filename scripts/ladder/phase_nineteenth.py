"""Whole-event replacement test on the synchronized 29 and 30 clocks."""
from mpmath import iv
from check_nineteenth import A,B
iv.dps=48

def phase(T):
    def total(k):
        angles=[iv.pi*(2*k*t)/870 for t in T]
        return sum(iv.cos(a) for a in angles),sum(iv.sin(a) for a in angles)
    a,b,c=[total(k) for k in (120,406,526)]
    re=a[0]*b[0]-a[1]*b[1]
    im=a[1]*b[0]+a[0]*b[1]
    return (re*c[0]+im*c[1],im*c[0]-re*c[1],[a,b,c])

for name,T,s in (("A",A,1),("B",B,-1)):
    re,im,V=phase(T)
    assert re>0 and s*im>0
    # Each sum moves by at most four under two replacements.
    # Bound the worst angular deviations by 0.28 + 0.61 + 0.19.
    for (x,y),j in zip(V,(28,61,19)):
        assert (x*x+y*y)*iv.sin(iv.mpf(j)/100)**2>16
    assert s*im*iv.cos(iv.mpf(128)/100)>re*iv.sin(iv.mpf(128)/100)
    print(name,"normalized real and imaginary parts",re/150**3,im/150**3)

bad=list(A)
for t in (638,130,565):
    bad[bad.index(t)]=851
rev=[(823-t)%870 for t in bad]
for name,T,s in (("A",bad,1),("B",rev,-1)):
    re,im,_=phase(T)
    assert s*im<0
    print(name,"damaged normalized imaginary part",im/150**3)
