"""Offline checks for both proofs. Run with Python 3.10+ without -O."""
from fractions import Fraction as F
from math import ceil, atanh, comb, cosh, pi, cos, prod, log, e
from mallard import witnesses, moments, COUNTS, N, high, low, cp_interval

def mul(x,y):
    out = [F(0)]*(len(x)+len(y)-1)
    for i,a in enumerate(x):
        for j,b in enumerate(y):
            out[i+j]+=a*b
    return out


def estimator(K,d,r):
    """Exact Bernstein coefficients. d and r may also be stress-test choices."""
    assert K>=2*d>=2 and r>=1
    t = F(16*d,K)
    m = d//r+1
    prev,curr = [1],[1,-2]
    for _ in range(1,m):
        nxt = mul(curr,[2,-4])
        for i,x in enumerate(prev):
            nxt[i]-=x
        prev,curr = curr,nxt
    Q = [1]
    for _ in range(r):
        Q = mul(Q,[F(-x,2*m*m) for x in curr[1:]])
    h = [sum(x/t**i*comb(d-i,j-i)/comb(K,j) for i,x in enumerate(Q) if i<=j)
         for j in range(d+1)]
    assert h[0]==1 and max(map(abs,h))<=49**d
    return Q,h


def estimate(K,counts):
    """The adaptive estimator, with a sample mean at K=1."""
    if K<1 or not counts or not all(isinstance(j,int) and 0<=j<=K for j in counts):
        raise ValueError("Supply nonempty integer counts in the range 0 through K.")
    n = len(counts)
    if K==1:
        return sum(counts)/n
    d = max(1,int(min(K/2,(1+log(n))/32)))
    _,h = coeffs(K,d)
    val = 1-sum(h[j] for j in counts if j<=d)/n
    return float(min(1,max(0,val)))


def match(K,a,b=1):
    x = [(a+b-(b-a)*cos(j*pi/K))/2 for j in range(K+1)]
    w = [prod(-v/(u-v) for l,v in enumerate(x) if l!=j) for j,u in enumerate(x)]
    S = sum(w[::2])
    return [(u,c/S) for u,c in zip(x,w)]+[(0,-1/S)]


def countdiff(K,atoms):
    return [sum(w*comb(K,j)*p**j*(1-p)**(K-j) for p,w in atoms)
            for j in range(K+1)]


def tests():
    exact = 0
    for K in (2,6,13,48,129):
        for d in {1,K//2}:
            for r in (1,2,4):
                Q,h = estimator(K,d,r)
                t = F(16*d,K)
                for p in map(lambda j:F(j,17),range(18)):
                    R = (1-p)**(K-d)*sum(x*(p/t)**i for i,x in enumerate(Q))
                    assert R==sum(x*comb(K,j)*p**j*(1-p)**(K-j) for j,x in enumerate(h))
                    exact+=1
    worst=0
    for K in range(1,11):
        for a in (0.01,0.05,0.1,0.2,0.4):
            pair = match(K,a)
            residual = max(map(abs,countdiff(K,pair)))
            worst=max(worst,residual)
            assert abs(-pair[-1][1]-1/cosh(K*atanh(a**.5))**2)<1e-11
    assert worst<1e-11
    for k in (4,20,100):
        for n in (4,128,10000):
            d = min(k,ceil(1+log(n)))
            b = d/(32*e*k)
            a = b/(4*d*d)
            pair = match(d,a,b)
            assert -pair[-1][1]>=.75-1e-11
            assert n*sum(map(abs,countdiff(k,pair)))/2 < 1/15
    # Positive epsilon, exactly matched soft model for the three-visit example.
    m = moments([F(x,N) for x in COUNTS])
    a,eta = F(1,10),F(1,10)
    _,_,L,U = witnesses(m,a)
    last = L
    for j in (2,4,6,8):
        p = F(1,10**j)
        w = eta*U/(1-eta)
        # Back off below the desired limiting low-tail weight.
        w*=1-5*p
        residual = tuple(x-w*p**i for i,x in enumerate(m,1))
        _,_,_,v = witnesses(residual,a)
        assert w<=eta*(v+w) and last<v+w<U/(1-eta)
        last=v+w
    assert U/(1-eta)-last < F(1,10**6)
    # K=3 with d=1 gives R=(1-p)^2 and h=(1,1/3,0,0).
    assert abs(estimate(3,[0,1,2,3]) - 2/3)<1e-12
    print("Single-power rational kernel identities",exact)
    print("Matched pairs",50,"with maximum count residual below 1e-11")
    print("Finite-sample total variation checks",9)
    print("Rational soft-threshold witnesses",4)
    print("Largest witness occupancy",f"{float(last):.10f}")


def bm(m):
    # The squared sine quotient expanded in cosines on the unit circle.
    a,b = [1],[1,-2]
    q = [F(1,m)] + [F(0)]*(m-1)
    for j in range(1,m):
        for i,x in enumerate(b):
            q[i] += F(2*(m-j),m*m)*x
        z = mul(b,[2,-4])
        for i,x in enumerate(a):
            z[i] -= x
        a,b = b,z
    return q


def coeffs(K,d):
    q = [F(1)]
    shift=2
    while shift<=d:
        q = mul(q,bm(1+d//shift))
        shift*=2
    assert q[0]==1 and len(q)<=d+1 and sum(map(abs,q))<=49**d
    h = [sum(x * F(K,16*d)**i * F(comb(d-i,j-i),comb(K,j))
             for i,x in enumerate(q) if i<=j) for j in range(d+1)]
    assert h[0]==1 and max(map(abs,h))<=49**d
    return q,h


def evalR(p,K,d):
    # Independent direct evaluation from the defining Chebyshev recurrence.
    y = p * F(K,16*d)
    if y==0:
        return F(1)
    x=1-2*y
    z=(1-p)**(K-d)
    shift=2
    while shift<=d:
        m=1+d//shift
        a,b=1,x
        for _ in range(1,m):
            a,b=b,2*x*b-a
        z *= (1-b)/(2*m*m*y)
        shift*=2
    return z


def adaptive_tests():
    count=0
    for d in (1,2,3,4,7,8,15,16,23,32):
        for K in (2*d,16*d,20*d):
            q,h=coeffs(K,d)
            for i in range(17):
                p=F(i,16)
                y=p*F(K,16*d)
                R=evalR(p,K,d)
                assert sum(c*comb(K,j)*p**j*(1-p)**(K-j)
                           for j,c in enumerate(h))==R
                if 0<y<=1:
                    Q=sum(c*y**j for j,c in enumerate(q))
                    for r in (1,2,3,9):
                        assert 0<=Q<=min(1,(4**r/(d*d*y))**r)
                count+=1
    print("Adaptive product rational identities",count)



def certificates():
    """Check the low and high polynomials against their moment evaluations."""
    count = 0
    for a in (F(1,100), F(1,20), F(1,10), F(1,5), F(2,5)):
        for i in range(1,101):
            s = F(i,100)
            for j in range(0,101,5):
                p = F(j,100)
                m = (p,p*p,p**3)
                assert low(m,s) == 1-(1-p)*(1-p/s)**2 <= 1
                if s >= a:
                    b = high(m,a,s)
                    assert b == 1-(1-p/a)*(1-p/s)**2
                    if p >= a:
                        assert b >= 1
                    elif p > 0:
                        assert b > 0
                    else:
                        assert b == 0
                count += 1
    # A small t can make the upper certificate negative below a.
    p,a,t = F(1,10),F(2,5),F(1,100)
    assert 1-(1-p/a)*(1-p/t)**2 < 0
    print("Polynomial grid and node checks",count)
    print("Unsafe upper tuning counterexample verified")


def binomial_checks():
    # Direct check of each exact inversion using the binomial tail.
    for x,n in ((39,191),(11,39),(15,28)):
        lo,hi = cp_interval(x,n)
        def tail(z,p):
            return sum(comb(n,j)*p**j*(1-p)**(n-j) for j in range(z,n+1))
        for z,p in ((x,lo),(n-x,1-hi)):
            assert tail(z,p) < F(1,120) <= tail(z,p+F(1,2**32))
    print("Outward-rounded binomial endpoints",6)


if __name__=="__main__":
    tests()
    adaptive_tests()
    certificates()
    binomial_checks()
