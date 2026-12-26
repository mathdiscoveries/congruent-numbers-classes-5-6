"""The coefficient formula of the slope program, against PARI.

The program takes a_k(E_n) = chi(k) a_k(E_1) for odd k, with a_k(E_1)
the sum of Re(alpha) over the primary Gaussian integers alpha = a + bi
(a odd, b even, a + b = 1 (mod 4)) of norm k, and chi(k) = (k/m) for
n = m odd, (2/k)(k/m) for n = 2m; a_k(E_n) = 0 for even k.  This script
computes these numbers with code of its own and compares them with
PARI's ellan(E_n, K) (through cypari) for every k <= K, on a sample of
targets fixed by the code: the first 20 targets of each class and 20
more spread evenly through T.

Prints the counts (cert/coeffs.out); exits 1 on any difference.
"""

# Standard Library
import argparse
import sys

# Third Party
import numpy as np
from cypari import pari

# First Party
import targets


def primary_sums(kmax):
    """a_k(E_1) for 0 <= k <= kmax, from the primary Gaussian integers."""
    out = np.zeros(kmax + 1, dtype=np.int64)
    top = int(kmax ** 0.5) + 1
    for a in range(-top, top + 1, 1):
        if a % 2 == 0:
            continue
        for b in range(-top - (top % 2), top + 1, 2):
            k = a * a + b * b
            if k <= kmax and (a + b) % 4 == 1:
                out[k] += a
    return out


def jacobi(k, m):
    return int(pari.kronecker(k, m))


def formula(n, kmax, base):
    m = n if n % 2 else n // 2
    out = np.zeros(kmax + 1, dtype=np.int64)
    for k in range(1, kmax + 1, 2):
        if base[k]:
            chi = jacobi(k, m)
            if n % 2 == 0:
                chi *= jacobi(2, k)
            out[k] = chi * base[k]
    return out


def sample():
    t = targets.targets()
    five = t[t % 8 == 5][:20].tolist()
    six = t[t % 16 == 6][:20].tolist()
    spread = t[np.linspace(0, t.size - 1, 20).astype(int)].tolist()
    return sorted(set(five + six + spread))


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__.split('\n')[0])
    parser.add_argument('-k', '--kmax', type=int, default=20000,
                        help='compare a_k for k <= KMAX (default 20000)')
    args = parser.parse_args(argv)
    pari.allocatemem(4 * 10**8, silent=True)
    base = primary_sums(args.kmax)
    numbers, off, compared = sample(), [], 0
    for n in numbers:
        e = pari.ellinit([0, 0, 0, -n * n, 0])
        ref = [int(v) for v in pari.ellan(e, args.kmax)]
        got = formula(n, args.kmax, base)[1:].tolist()
        compared += len(ref)
        if ref != got:
            off.append(n)
    print(f'PARI {pari.version()}')
    print(f'targets compared: {len(numbers)}; coefficients a_k, '
          f'1 <= k <= {args.kmax}, compared: {compared}; targets that '
          f'differ: {len(off)}')
    print('PASS' if not off else f'FAIL: {off[:10]}')
    return 1 if off else 0


if __name__ == '__main__':
    sys.exit(main())
