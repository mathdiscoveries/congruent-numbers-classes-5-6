"""The target set of the paper and the two classical families inside it.

T(lo, hi) is the set of squarefree n with lo < n < hi and n = 5 (mod 8)
or n = 6 (mod 16).  The paper's range is lo = 20,000,000, hi =
25,000,000.  Family A is the primes p = 5 (mod 8) in T; family B is the
numbers 2p in T with p prime, which forces p = 3 (mod 8).

Everything here is exact integer arithmetic on numpy integer arrays: a
sieve by the squares of the primes up to sqrt(hi) for squarefreeness and
a segmented sieve of Eratosthenes for primality.  The module is
imported by recompute.py and by the other certificate scripts, so it
defines the set once.

Run as a script, it prints the counts (cert/targets.out).
"""

# Standard Library
import argparse
import math
import sys

# Third Party
import numpy as np

LO = 20_000_000
HI = 25_000_000


def small_primes(limit):
    """The primes p <= limit, by the sieve of Eratosthenes."""
    flags = np.ones(limit + 1, dtype=bool)
    flags[:2] = False
    for p in range(2, math.isqrt(limit) + 1):
        if flags[p]:
            flags[p * p::p] = False
    return np.nonzero(flags)[0]


def squarefree_mask(lo, hi):
    """mask[i] says whether lo + 1 + i is squarefree, for lo < n < hi."""
    first = lo + 1
    mask = np.ones(hi - first, dtype=bool)
    for p in small_primes(math.isqrt(hi)):
        q = int(p) * int(p)
        start = (-first) % q
        mask[start::q] = False
    return mask


def prime_mask(lo, hi):
    """mask[i] says whether lo + 1 + i is prime, for lo < n < hi."""
    first = lo + 1
    mask = np.ones(hi - first, dtype=bool)
    for p in small_primes(math.isqrt(hi)):
        p = int(p)
        start = max(p * p, ((first + p - 1) // p) * p) - first
        mask[start::p] = False
    if first <= 1:
        mask[:2 - first] = False
    return mask


def targets(lo=LO, hi=HI):
    """The sorted array of T(lo, hi)."""
    n = np.arange(lo + 1, hi, dtype=np.int64)
    keep = squarefree_mask(lo, hi) & ((n % 8 == 5) | (n % 16 == 6))
    return n[keep]


def family_a(lo=LO, hi=HI):
    """The primes p = 5 (mod 8) with lo < p < hi."""
    n = np.arange(lo + 1, hi, dtype=np.int64)
    return n[prime_mask(lo, hi) & (n % 8 == 5)]


def family_b(lo=LO, hi=HI):
    """The numbers 2p with lo < 2p < hi, p prime and p = 3 (mod 8)."""
    plo, phi = lo // 2, (hi + 1) // 2
    p = np.arange(plo + 1, phi, dtype=np.int64)
    p = p[prime_mask(plo, phi) & (p % 8 == 3)]
    two_p = 2 * p
    return two_p[(two_p > lo) & (two_p < hi)]


def counts(lo=LO, hi=HI):
    """The counts the paper prints, as a dict."""
    t = targets(lo, hi)
    a, b = family_a(lo, hi), family_b(lo, hi)
    assert np.isin(a, t).all() and np.isin(b, t).all()
    out = {
        'targets': int(t.size),
        'class5': int(np.count_nonzero(t % 8 == 5)),
        'class6': int(np.count_nonzero(t % 16 == 6)),
        'family_a': int(a.size),
        'family_b': int(b.size),
    }
    out['families'] = out['family_a'] + out['family_b']
    out['rest'] = out['targets'] - out['families']
    return out


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__.split('\n')[0])
    parser.add_argument('-l', '--low', type=int, default=LO,
                        help='lower end, excluded (default %(default)s)')
    parser.add_argument('-u', '--upper', type=int, default=HI,
                        help='upper end, excluded (default %(default)s)')
    args = parser.parse_args(argv)
    out = counts(args.low, args.upper)
    print(f'range: {args.low} < n < {args.upper}')
    for key, value in out.items():
        print(f'{key}: {value}')
    return 0


if __name__ == '__main__':
    sys.exit(main())
