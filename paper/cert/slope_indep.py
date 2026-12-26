"""An independent computation of L'(E_n, 1) for a few n.

This shares no code with src/cn_l1.c.  It sums the series

    L'(E_n, 1) = 2 sum_alpha Re(alpha) chi(N alpha) / N alpha
                   * E_1(2 pi N alpha / sqrt(N_n))

directly over the primary Gaussian integers alpha = a + bi (a odd,
b even, a + b = 1 (mod 4)) of norm at most K, without first collecting
the coefficients a_k; it takes E_1 from scipy.special.exp1, the symbol
chi from Legendre tables of the primes of m (n = m or n = 2m, m odd),
and sums in float64 blocks combined by math.fsum.  N_n = 32 n^2 for odd
n and 16 n^2 for even n.  K is the least multiple of 1/8 of 1/c for
which the paper's tail bound is at most 10^-9.

Mode -p checks the method against PARI's lfun(E, 1, 1) (through cypari) for
every squarefree n <= 400 in the classes 5, 6 and 7 (mod 8): every
difference must be at most PARI_TOL = 2 * 10^-11, the bound the paper
states.  Mode -r computes the targets listed by -n and compares each with
the range run's row: the two values must differ by at most the run's
printed bound B, the bound the paper states.  Largest differences are
printed rounded up to four significant digits.

Needs numpy and scipy (and cypari2 for -p).  Writes nothing but stdout
(cert/slope_indep.out).  Exits 1 on any failure.
"""

# Standard Library
import argparse
import math
import sys

# Third Party
import numpy as np
from scipy.special import exp1

TAU = 1e-9
BLOCK = 1 << 22
PARI_TOL = 2e-11      # the paper's stated bound for mode -p


def tail_bound(c, k):
    r = math.sqrt(k)
    return (math.pi / 4 * math.exp(-c * k) / (k * r)
            * ((r + 2) ** 2 / c + (1 + 2 / r) / (c * c)))


def odd_primes(m):
    out, p = [], 3
    while p * p <= m:
        if m % p == 0:
            out.append(p)
            m //= p
            assert m % p, 'not squarefree'
        p += 2
    if m > 1:
        out.append(m)
    return out


def legendre_table(p):
    table = -np.ones(p, dtype=np.int8)
    table[0] = 0
    table[(np.arange(1, p, dtype=np.int64) ** 2) % p] = 1
    return table


def lprime(n):
    """L'(E_n, 1) by the direct sum, with K and the number of terms."""
    m = n if n % 2 else n // 2
    assert n % 2 or m % 2, 'n = 2 (mod 4) only'
    root = math.sqrt(32.0) * n if n % 2 else 4.0 * n
    c = 2 * math.pi / root
    t = 4.0
    while tail_bound(c, t / c) > TAU:
        t += 0.125
    kmax = math.ceil(t / c)
    tables = [(p, legendre_table(p)) for p in odd_primes(m)]
    top = math.isqrt(kmax)
    sums, count = [], 0
    pending_a, pending_b = [], []
    size = 0

    def flush():
        nonlocal count
        a = np.concatenate(pending_a)
        b = np.concatenate(pending_b)
        k = a * a + b * b
        chi = np.ones(k.size, dtype=np.int8)
        for p, table in tables:
            chi *= table[k % p]
        if n % 2 == 0:
            chi[(k & 7) == 5] *= -1
        keep = chi != 0
        k, a, chi = k[keep], a[keep], chi[keep]
        terms = a * chi / k * exp1(c * k)
        sums.append(float(np.sum(terms)))
        count += k.size
        pending_a.clear()
        pending_b.clear()

    for a in range(-top - 1, top + 2):
        if a % 2 == 0:
            continue
        room = kmax - a * a
        if room < 0:
            continue
        r = math.isqrt(room)
        b0 = 0 if a % 4 == 1 else 2
        start = b0 - 4 * ((r + b0) // 4)  # least b >= -r, b = b0 (mod 4)
        b = np.arange(start, r + 1, 4, dtype=np.int64)
        b = b[b * b <= room]
        if b.size == 0:
            continue
        pending_a.append(np.full(b.size, a, dtype=np.int64))
        pending_b.append(b)
        size += b.size
        if size >= BLOCK:
            flush()
            size = 0
    if pending_a:
        flush()
    return 2 * math.fsum(sums), kmax, count


def up4(value):
    """A nonnegative float printed with four significant digits, rounded
    up (the printed number is never below the value)."""
    text = '%.3e' % value
    while float(text) < value:
        mant, exp = text.split('e')
        text = '%.3e' % float('%.3fe%s' % (float(mant) + 0.001, exp))
    return text


def squarefree(n):
    d = 2
    while d * d <= n:
        if n % (d * d) == 0:
            return False
        d += 1
    return True


def pari_mode(limit):
    from cypari import pari
    pari.set_real_precision(30)
    worst, off, numbers = 0.0, [], []
    for n in range(5, limit + 1):
        if n % 8 not in (5, 6, 7) or not squarefree(n):
            continue
        numbers.append(n)
        e = pari.ellinit([0, 0, 0, -n * n, 0])
        ref = float(pari.lfun(e, 1, 1))
        val, _, _ = lprime(n)
        worst = max(worst, abs(val - ref))
        if abs(val - ref) > PARI_TOL:
            off.append(n)
    print(f'PARI lfun(E_n, 1, 1) for the {len(numbers)} squarefree n <= '
          f'{limit} in the classes 5, 6, 7 (mod 8): off by more than '
          f'{PARI_TOL:.0e} at {len(off)}; largest difference {worst!r} '
          f'(at most {up4(worst)})')
    return not off


def range_mode(numbers, run_rows):
    ok = True
    for n in numbers:
        val, kmax, count = lprime(n)
        row = run_rows[n]
        gap = abs(val - row[3])
        good = gap <= row[6]
        ok &= good
        print(f'n = {n}: direct sum {val:.12f} ({count} terms, K = {kmax}); '
              f'run {row[3]:.12f}, B {row[6]:.3e}, flag {row[7]}; '
              f'difference at most {up4(gap)}: '
              f'{"within B" if good else "OUTSIDE B"}')
    return ok


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__.split('\n')[0])
    parser.add_argument('-p', '--pari', type=int, default=0,
                        help='check against PARI for n up to this')
    parser.add_argument('-r', '--range', action='store_true',
                        help='compare with the range run')
    parser.add_argument('-n', '--numbers', type=int, nargs='*',
                        default=[], help='targets for -r')
    args = parser.parse_args(argv)
    ok = True
    if args.pari:
        ok &= pari_mode(args.pari)
    if args.range:
        # First Party
        import table
        rows = {r[0]: r for r in table.read_values(table.RUN)}
        ok &= range_mode(args.numbers, rows)
    print('PASS' if ok else 'FAIL')
    return 0 if ok else 1


if __name__ == '__main__':
    sys.exit(main())
