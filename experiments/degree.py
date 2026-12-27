"""Deterministic checks of degree selection for occupancy estimation.

Python 3.10+, standard library. Run with python -I -B degree.py.
The displayed bias, variance and RMSE concern the estimator before
projection. Exact rational moments are rounded only for printing.
"""

from fractions import Fraction as F
from math import comb, factorial, floor, log, sqrt


def exp_bounds(x):
    """Enclose exp(x) for a nonnegative integer via a geometric tail."""
    total = term = F(1)
    for i in range(1, 10*x + 41):
        term *= F(x, i)
        total += term
    return total, total + term * F(x, i+1-x)


def log_limit(n):
    m = floor(1+log(n))
    if not exp_bounds(m-1)[1] <= n < exp_bounds(m)[0]:
        raise ArithmeticError("Uncertified logarithmic cutoff")
    return m


def multiply(a, b):
    out = [F(0)] * (len(a)+len(b)-1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            out[i+j] += x*y
    return out


def factor(m):
    prev, cur = [1], [1, -2]
    for _ in range(1, m):
        nxt = multiply(cur, [2, -4])
        for i, x in enumerate(prev):
            nxt[i] -= x
        prev, cur = cur, nxt
    return [-F(x)/(2*m*m) for x in cur[1:]]


def scores(K, d):
    if d == 1:
        return [F(1)]  # Positive-count proportion.
    q = [F(1)]
    part = d//2
    while part:
        q = multiply(q, factor(part+1))
        part //= 2
    q.extend([F(0)]*(d+1-len(q)))
    inv_t = F(K, 16*d)
    h = [sum(q[i]*inv_t**i*comb(d-i, j-i) for i in range(j+1))
         / comb(K, j) for j in range(d+1)]
    # Independent check of the Bernstein expansion at rational probabilities.
    for p in (F(0), F(1, 2*K), F(1, 3), F(1)):
        lhs = sum(w*comb(K, j)*p**j*(1-p)**(K-j) for j, w in enumerate(h))
        rhs = (1-p)**(K-d)*sum(x*(p*inv_t)**i for i, x in enumerate(q))
        if lhs != rhs:
            raise ArithmeticError("Bernstein expansion mismatch")
    return h


def select(n, K):
    d = max(1, min(K//2, log_limit(n)))
    h = scores(K, d)
    # Verify the coefficient inequality against a rational lower bound
    # on the exponential in the theorem for these specific examples.
    x = exp_bounds(1)[0]*d/12
    lower = sum(x**i/factorial(i) for i in range(12))
    if max(map(abs, h)) > F(3, 2)*lower:
        raise ArithmeticError("Score bound check failed")
    return d, h


def power_counts(K, alpha):
    """Conditional P has CDF t**alpha, so J is beta-binomial."""
    mass = [F(1)]
    for j in range(K):
        mass.append(mass[-1]*(alpha+j)/(j+1))
    total = sum(mass)
    return [u/total for u in mass]


def discrete_counts(K):
    """One occupied site in ten has p=0.01, the rest have p=0.5."""
    law = [(F(1, 10), F(1, 100)), (F(9, 10), F(1, 2))]
    return [comb(K, j)*sum(w*p**j*(1-p)**(K-j) for w, p in law)
            for j in range(K+1)]


def assess(n, law, h):
    psi = F(3, 5)
    if sum(law) != 1 or h[0] != 1:
        raise ArithmeticError("Invalid probabilities or score")
    # E[h_J] and E[h_J^2] include absences. Unlisted scores vanish.
    mean = 1-psi + psi*sum(u*v for u, v in zip(law, h))
    second = 1-psi + psi*sum(u*v*v for u, v in zip(law, h))
    bias = 1-mean-psi
    variance = (second-mean**2)/n
    mse = bias**2 + variance
    # Sum the loss for each possible count, then average over sites.
    check = (1-psi)*psi**2
    check += psi*sum(u*(1-psi-(h[j] if j < len(h) else 0))**2
                     for j, u in enumerate(law))
    if (check + (n-1)*bias**2)/n != mse:
        raise ArithmeticError("MSE decomposition mismatch")
    return bias, variance, mse


def main():
    print("Occupancy = 0.6. Scores are evaluated before projection.")
    print("n        K   d   law        bias          variance       RMSE       positive RMSE")
    for n, K in [(1000, 3), (1000, 12), (1000, 64), (1000, 256),
                 (1000, 512), (10**6, 256)]:
        d, h = select(n, K)
        for name, law in [("power0.5", power_counts(K, F(1, 2))),
                          ("power1", power_counts(K, F(1))),
                          ("discrete", discrete_counts(K))]:
            bias, var, mse = assess(n, law, h)
            ref = assess(n, law, [F(1)])[2]
            print(f"{n:<8} {K:3} {d:3}  {name:8}  {float(bias): .6e} "
                  f"{float(var):.6e}  {sqrt(mse):.8f}  {sqrt(ref):.8f}")


if __name__ == "__main__":
    main()
