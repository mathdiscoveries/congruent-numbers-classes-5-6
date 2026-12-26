"""PARI's root number and conductor of E_n for every target, again.

For every n of targets.targets() this asks PARI (through cypari, on this
machine) for ellrootno(E_n) and the conductor ellglobalred(E_n)[1] of
E_n: y^2 = x^3 - n^2 x, and checks that the root number is -1 and the
conductor is 32 n^2 for odd n and 16 n^2 for even n.  PARI computes both
from the equation (Tate's algorithm and local root numbers), with no
use of the congruence class.  This replays the sign file of the range
run on another machine and PARI build.

Prints the counts and the PARI version (cert/signs.out); exits 1 on any
failure.
"""

# Standard Library
import argparse
import sys

# Third Party
from cypari import pari

# First Party
import targets


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__.split('\n')[0])
    parser.add_argument('-s', '--step', type=int, default=1,
                        help='check every step-th target (default 1: all)')
    args = parser.parse_args(argv)
    pari.allocatemem(2 * 10**8, silent=True)
    numbers = targets.targets()[::args.step]
    off = []
    for n in numbers.tolist():
        e = pari.ellinit([0, 0, 0, -n * n, 0])
        root = int(pari.ellrootno(e))
        cond = int(pari.ellglobalred(e)[0])
        if root != -1 or cond != (32 if n % 2 else 16) * n * n:
            off.append(n)
    print(f'PARI {pari.version()}')
    print(f'targets checked: {len(numbers)}; root number -1 and conductor '
          f'32 n^2 (odd n) or 16 n^2 (even n): {len(numbers) - len(off)}; '
          f'off: {len(off)}')
    print('PASS' if not off else f'FAIL: {off[:10]}')
    return 1 if off else 0


if __name__ == '__main__':
    sys.exit(main())
