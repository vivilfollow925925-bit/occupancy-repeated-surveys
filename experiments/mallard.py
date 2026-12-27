"""Three-visit worked example. Python 3.10+, standard library only."""
from fractions import Fraction as F
from itertools import product
from math import comb

if not __debug__:
    raise RuntimeError("Run without -O to keep the certificate checks enabled.")

# Pooled three-visit histories from complete rows of unmarked 1.5.2, mallard.y.
# See README.md for the source, aggregation and interpretation of each column.

HISTORY = {"000":152, "001":3, "010":5, "011":1, "100":3, "101":4, "110":8, "111":15}
N = sum(HISTORY.values())
COUNTS = [sum(v for k,v in HISTORY.items() if k.count("1")==j) for j in range(4)]


def moments(q):
    _, a,b,c = q
    return (a+2*b)/3+c, b/3+c, c


def low(m,s):
    x,y,z = m
    return x+2*(x-y)/s-(y-z)/s**2


def high(m,a,t):
    assert 0<a<=t<=1
    x,y,z = m
    return (x-2*(y-a*x)/t+(z-a*y)/t**2)/a


def pair(m,left,right):
    x,y,z = m
    w = (right*x-y)/(left*(right-left))
    v = (y-left*x)/(right*(right-left))
    assert 0 < left < right <= 1 and min(w,v) >= 0
    assert tuple(w*left**i+v*right**i for i in (1,2,3)) == m
    return w,v


def witnesses(m,a):
    """Verify the two extremizers for nondegenerate three-visit moments."""
    x,y,z = m
    assert x>y and y>a*x
    s,t = (y-z)/(x-y), (z-a*y)/(y-a*x)
    assert s>=a and a<t<=1
    L,U = low(m,s),high(m,a,t)
    lower = pair(m,s,F(1))
    assert sum(lower) == L <= 1
    assert min(lower)>0  # An interior positive node and a node at 1.
    assert sum(pair(m,a,t)) == U >= L
    return s,t,L,U


def cp_interval(x,n):
    # Bonferroni 0.05/3 per binomial, outward rounding on a dyadic grid.
    def lo(success):
        if not success:
            return F(0)
        A,B = 0, 2**32
        den = B
        terms = [(i,comb(n,i)) for i in range(success,n+1)]
        while B-A>1:
            mid = (A+B)//2
            tail = sum(c * mid**i * (den-mid)**(n-i) for i,c in terms)
            if 120*tail < den**n:
                A = mid
            else:
                B = mid
        return F(A,den)
    return lo(x),1-lo(n-x)


def vertices():
    _,one,two,three = COUNTS
    pos = one+two+three
    for u,v,w in product(cp_interval(pos,N), cp_interval(one,pos), cp_interval(three,two+three)):
        yield 1-u,u*v,u*(1-v)*(1-w),u*(1-v)*w


def outer(corners,a,eta):
    # A shared certificate is used across the box before optimization.
    # Each linear (or linear-fractional) bound is evaluated at all 8 vertices.
    grid = [F(i,100) for i in range(1,101)]
    # Optimize one common certificate at a time over all vertices.
    assert len(corners)==8 and all(q[0]>0 for q in corners)
    def bound(upper,hidden):
        vals = []
        for t in grid:
            # On the low tail the upper certificate must stay nonnegative.
            if upper and t < a:
                continue
            values = []
            for q in corners:
                p = 1-q[0]
                b = high(moments(q),a,t)/(1-eta) if upper else low(moments(q),t)
                values.append((b-p)/q[0] if hidden else b)
            vals.append((max if upper else min)(values))
        if upper:
            return min([1]+vals)
        return max([0 if hidden else min(1-q[0] for q in corners)]+vals)
    return tuple(bound(up,h) for h in (False,True) for up in (False,True))


def exchangeability():
    groups = [[v for k,v in HISTORY.items() if k.count("1")==j] for j in (1,2)]
    def score(g):
        n = sum(g)
        return F(sum((3*x-n)**2 for x in g),3*n)
    def null(n):
        for x in range(n+1):
            for y in range(n-x+1):
                yield score([x,y,n-x-y]),comb(n,x)*comb(n-x,y)
    test = sum(map(score,groups))
    n1,n2 = map(sum,groups)
    tail = sum(w*v for (x,w),(y,v) in product(null(n1),null(n2)) if x+y>=test)
    return test,F(tail,3**(n1+n2))


def fmt(xs):
    return " ".join(f"{float(x):.6f}" for x in xs)


if __name__=="__main__":
    assert N==191 and COUNTS==[152,11,13,15]
    q = [F(j,N) for j in COUNTS]
    m = moments(q)
    print("count",COUNTS,"moments",*m)
    print("exchangeability T p",fmt(exchangeability()))
    corners = list(vertices())
    print("a eta | plug_in psi_min psi_sup hidden_min hidden_sup | 95% outer psi_min psi_max hidden_min hidden_max")
    for a,eta in product(map(lambda i:F(i,100),(1,5,10,20,40)),[F(0),F(1,10)]):
        s,t,L,U = witnesses(m,a)
        R = min(1,U/(1-eta))
        plug = (L,R,(L+q[0]-1)/q[0],(R+q[0]-1)/q[0])
        bounds = outer(corners,a,eta)
        for i in (0,2):
            assert 0 <= bounds[i] <= plug[i] <= plug[i+1] <= bounds[i+1] <= 1
        print(fmt((a,eta)),"|",fmt(plug),"|",fmt(bounds))
