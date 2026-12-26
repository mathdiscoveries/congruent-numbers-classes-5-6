"""Outward bounds for the main proof: B# = T+ + R# for one row of the run.

The proof of the paper's Theorem 3 does not use the bounds the program
printed.  For each row (n, K, terms, l1) it uses

    |L'(E_n, 1) - l1| <= T(K) + R#   (Lemmas 9 and 11 of the paper),

where T(K) is the tail bound of Lemma 9 at the exact c = 2 pi / sqrt(N)
and R# the rounding bound of Lemma 11, which needs only n, K, the count
`terms` of summed terms and the printed l1:

    R# = (10^-16 + u (1 + 10^-16)) |l1|
         + 2 (gamma(beta + 1) (1 + gamma(1023)) + gamma(1023))
             (1 + gamma(3)) (A + eps W)
         + 2 (eps (1 + gamma(3)) W + gamma(3) A),

with u = 2^-53, gamma(j) = j u / (1 - j u), beta = terms // 1024,
eps = 4 * 10^-14 (the bound on one E_1 value, cn_e1_bound.py), and the
analytic bounds

    W = pi (sqrt K + 2)^2 / (8 sqrt K) + (pi / 16)(2 sqrt K + 6 + 4 log K)
      >= sum_{k <= K} |a_k(E_1)| / k,
    A = (log(1 / c) + e^-1) W >= sum_{k <= K} |a_k(E_1)| / k E_1(c k);

log K and log(1 / c) are taken at the run's largest K and least c, one
bound each for every row (log increases).

Everything is evaluated in Python's decimal arithmetic at 40 digits with
directed rounding: sums, products and quotients of positive numbers are
rounded up (or down where a lower bound is needed), and the results of
exp, ln and sqrt, which the decimal module rounds correctly to nearest,
are moved two units of the 40th digit outward.  So each function returns
an upper bound for the exact real number it names; no C library function
and no binary floating point enters.

Draft 3 patch: replace ambient-context `-DOWN.multiply(c, k)` and `abs(l1)`
with exact context-free `.copy_negate()` / `.copy_abs()` so 28-digit
ambient decimal truncation never flips the outward exponential bound.
"""

# Standard Library
import decimal
import math

PREC = 40
UP = decimal.Context(prec=PREC, rounding=decimal.ROUND_CEILING)
DOWN = decimal.Context(prec=PREC, rounding=decimal.ROUND_FLOOR)
NEAR = decimal.Context(prec=PREC)
Dec = decimal.Decimal

# pi = 3.14159265358979323846264338327950288419716939937510...
PI_LO = Dec('3.141592653589793238462643383279502884197')
PI_HI = Dec('3.141592653589793238462643383279502884198')
U = UP.divide(1, 2 ** 53)        # 2^-53, exact in 40 digits
EPS = Dec('4E-14')              # cn_l1.c's E1_ABS, proved by cn_e1_bound.py
PRINT_REL = Dec('1E-16')        # %.17g: |printed - double| <= 10^-16 |printed|
BLOCK = 1024


def _out(value, steps, ctx_step):
    for _ in range(steps):
        value = ctx_step(value)
    return value


def exp_hi(x):
    return _out(NEAR.exp(x), 2, NEAR.next_plus)


def ln_hi(x):
    return _out(NEAR.ln(x), 2, NEAR.next_plus)


def sqrt_lo_hi(k):
    """A lower and an upper bound for sqrt(k), k a positive integer below
    10^10, exact decimals of 30 places from the integer square root."""
    s = math.isqrt(k * 10 ** 60)      # s^2 <= k 10^60 < (s + 1)^2
    assert 0 < k < 10 ** 10
    return Dec(f'{s}E-30'), Dec(f'{s + 1}E-30')


SQRT32_LO, SQRT32_HI = sqrt_lo_hi(32)
INV_E_HI = exp_hi(Dec(-1))


def c_low(n):
    """A lower bound for c = 2 pi / sqrt(N), N = 32 n^2 (n odd) or
    16 n^2 (n even)."""
    root_hi = UP.multiply(SQRT32_HI, n) if n % 2 else Dec(4 * n)
    return DOWN.divide(DOWN.multiply(2, PI_LO), root_hi)


def gamma(j):
    """An upper bound for j u / (1 - j u)."""
    ju = UP.multiply(j, U)
    return UP.divide(ju, DOWN.subtract(1, ju))


G3, G1023 = gamma(3), gamma(BLOCK - 1)
ONE_G3 = UP.add(1, G3)
OUT_REL = UP.add(PRINT_REL, UP.multiply(U, UP.add(1, PRINT_REL)))


def square_hi(x):
    return UP.multiply(x, x)


def tail_upper(n, k):
    """T+ >= T(K) of Lemma 9 at the exact c, K = k."""
    c = c_low(n)
    r_lo, r_hi = sqrt_lo_hi(k)
    e = exp_hi(DOWN.multiply(c, k).copy_negate())  # >= exp(-c K), exact negate
    first = UP.divide(square_hi(UP.add(r_hi, 2)), c)
    # every denominator is a lower bound, every numerator an upper bound
    second = UP.divide(UP.add(1, UP.divide(2, r_lo)), DOWN.multiply(c, c))
    front = UP.divide(UP.multiply(UP.divide(PI_HI, 4), e),
                      DOWN.multiply(k, r_lo))
    return UP.multiply(front, UP.add(first, second))


def weight_upper(k, ln_k):
    """W >= sum_{k' <= K} |a_k'(E_1)| / k' (Lemma 11); ln_k is an upper
    bound for log K (one bound for the whole run, from its largest K)."""
    r_lo, r_hi = sqrt_lo_hi(k)
    head = UP.divide(UP.multiply(PI_HI, square_hi(UP.add(r_hi, 2))),
                     DOWN.multiply(8, r_lo))
    body = UP.add(UP.add(UP.multiply(2, r_hi), 6), UP.multiply(4, ln_k))
    return UP.add(head, UP.multiply(UP.divide(PI_HI, 16), body))


def run_logs(k_max, c_min):
    """Upper bounds for log K and for E_1(c) over a whole run: log K_max,
    and log(1 / c_min) + e^-1 >= E_1(c_min) >= E_1(c k) (E_1 decreases,
    and E_1(x) <= log(1 / x) + e^-1 for 0 < x < 1)."""
    assert 0 < c_min < 1
    return ln_hi(Dec(k_max)), UP.add(ln_hi(UP.divide(1, c_min)), INV_E_HI)


def rounding_upper(k, terms, l1, logs):
    """R# of Lemma 11 for one row; l1 is the printed value, a Decimal,
    and logs the pair of run_logs."""
    ln_k, e1c = logs
    w = weight_upper(k, ln_k)
    a = UP.multiply(e1c, w)
    # beta + 1 additions into the wide accumulator, each rounded with a
    # unit roundoff of at most u (x87 extended has 2^-64; u is enough)
    gwide = gamma(terms // BLOCK + 1)
    carry = UP.add(UP.multiply(gwide, UP.add(1, G1023)), G1023)
    summing = UP.multiply(UP.multiply(UP.multiply(2, carry), ONE_G3),
                          UP.add(a, UP.multiply(EPS, w)))
    term_err = UP.multiply(2, UP.add(UP.multiply(UP.multiply(EPS, ONE_G3), w),
                                     UP.multiply(G3, a)))
    printing = UP.multiply(OUT_REL, l1.copy_abs())
    return UP.add(UP.add(summing, term_err), printing)


def sharp_bound(n, k, terms, l1, logs):
    """B# = T+ + R#, an upper bound for |L'(E_n, 1) - l1| under (H)."""
    return UP.add(tail_upper(n, k), rounding_upper(k, terms, l1, logs))
