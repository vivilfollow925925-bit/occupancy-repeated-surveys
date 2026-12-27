"""Finite checks for the extrapolation bounds. Standard library, Python 3.10+.

The waiting-time identity is exact. Filter calculations use binary64.
No input files, downloads, simulation or optimization packages are required.
"""
from fractions import Fraction as F
from math import asin, comb, cos, exp, fsum, isclose, prod, sin, sqrt


def check_waits():
    total = 0
    for d in range(1, 6):
        for shift in range(1, 7):
            p = [F(shift + j*j, shift + d*d + 3) for j in range(d+1)]
            ell = [prod(v/(v-u) for v in p if v != u) for u in p]
            # State j: the first j successes have occurred, the next is pending.
            state = [F(1)] + [F(0)]*len(p)
            for n in range(21):
                gap = 1 - sum(w*(1-v)**n for w, v in zip(ell, p))
                assert gap == state[-1] and 0 <= gap <= 1
                assert (gap == 0) == (n <= d)
                if n == d+1:
                    assert gap == prod(p)
                total += 1
                for j in reversed(range(len(p))):
                    flow = state[j]*p[j]
                    state[j+1] += flow
                    state[j] -= flow
    return total


def taper(u):
    if u <= 0.5:
        return 1.0
    if u >= 1.0:
        return 0.0
    a, b = exp(-1/(1-u)), exp(-1/(u-0.5))
    return a/(a+b)


def transform(m, tau, d):
    """Pr(|Z|=j) times the smooth multiplier, for j=0,...,d."""
    w = [1.]
    for _ in range(m):
        out = [0.]*(len(w)+2)
        for j, x in enumerate(w):
            out[j] += x*tau/4
            out[j+1] += x*(1-tau/2)
            out[j+2] += x*tau/4
        w = out
    assert isclose(fsum(w), 1, abs_tol=5e-14, rel_tol=0)
    return [w[m+j]*(1 if j == 0 else 2)*taper(j/d) for j in range(d+1)]


def multiply(a, b):
    z = [0.]*(len(a)+len(b)-1)
    for j, x in enumerate(a):
        for i, y in enumerate(b):
            z[j+i] += x*y
    return z


def make_scores(K, tau, w):
    """Monomial Chebyshev recurrence followed by Bernstein conversion."""
    d = len(w)-1
    T = [[1.], [1., -2.]]
    for j in range(2, d+1):
        v = multiply([2., -4.], T[j-1])
        for i, x in enumerate(T[j-2]):
            v[i] -= x
        T.append(v)
    dyadic, h = [1.], d//2
    while h:
        dyadic = multiply(dyadic, [-x/(2*(h+1)**2) for x in T[h+1][1:]])
        h //= 2
    a = [0.]*(d+1)
    for v, poly in zip(w, T):
        for i, x in enumerate(poly):
            a[i] += v*x
    for i, x in enumerate(dyadic):
        a[i] += (1-fsum(w))*x
    return [fsum(a[i]*tau**(-i)*comb(d-i, j-i) for i in range(j+1))
            / comb(K, j) for j in range(d+1)]


def check_filters():
    total = 0
    for K, d in [(2, 1), (5, 2), (6, 3), (15, 6), (64, 4), (100, 3),
                 (128, 5), (192, 8)]:
        tau = min(1, 16*d/K)
        for N in (K+1, 2*K, 4*K):
            m = N-K+d
            w = transform(m, tau, d)
            eps = 1-fsum(w)
            assert -1e-13 <= eps <= 2*exp(-K*d/(66*N))+1e-13
            h = make_scores(K, tau, w)
            assert abs(h[0]-1) < 1e-13
            for i in range(65):
                y = i/64
                theta = 2*asin(sqrt(y))
                p = tau*y
                q = fsum(x*cos(j*theta) for j, x in enumerate(w))
                assert abs(q-(1-p)**m) <= eps + 1e-12
                Qd, part = 1., d//2
                while part and y:
                    b = part+1
                    Qd *= (sin(b*theta/2)/(b*sqrt(y)))**2
                    part //= 2
                exact_form = (1-p)**(K-d)*(q+eps*Qd)
                by_counts = fsum(x*comb(K, j)*p**j*(1-p)**(K-j)
                                 for j, x in enumerate(h))
                assert abs(exact_form-by_counts) < 1e-10
                total += 1
    return total


if __name__ == "__main__":
    print("Exact rational waiting-time checks:", check_waits())
    print("Floating-point count and filter checks:", check_filters())
