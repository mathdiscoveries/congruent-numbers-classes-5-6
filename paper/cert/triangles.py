"""Check the rational right triangles for the numbers flagged small.

For each line {n, a, b, c} of the three certificate files this script
checks, in exact rational arithmetic (Python's fractions), that a, b, c
are positive, a^2 + b^2 = c^2 and ab/2 = n, and that the point
x = n(a + c)/b, y = 2 n^2 (a + c)/b^2 lies on y^2 = x^3 - n^2 x with
y != 0.  It then checks that the files name exactly the numbers of
small.txt, each once, and that each of those numbers is in the target
set of targets.py.  It shares no code with the search that found the
triangles or with the checker the run used.

It prints the counts and the sizes of the triangles (cert/triangles.out)
and exits 1 on any failure.
"""

# Standard Library
import argparse
import hashlib
import json
import sys
from fractions import Fraction
from pathlib import Path

# First Party
import targets

HERE = Path(__file__).resolve().parent
FILES = ('past3-pass2.json', 'past3-pass3.json', 'left3-pass2.json')


def holds(n, a, b, c):
    """Whether (a, b, c) is a rational right triangle of area n, and the
    point it gives on E_n is not of order 2."""
    if not (a > 0 and b > 0 and c > 0):
        return False
    if a * a + b * b != c * c or a * b != 2 * n:
        return False
    x = n * (a + c) / b
    y = 2 * n * n * (a + c) / (b * b)
    return y != 0 and y * y == x ** 3 - n * n * x


def digits(q):
    """The number of characters of the fraction as printed, num/den."""
    return len(str(q.numerator)) + (len(str(q.denominator)) + 1
                                    if q.denominator != 1 else 0)


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__.split('\n')[0])
    parser.add_argument('-d', '--data', type=Path,
                        default=HERE / 'data',
                        help='the data folder (default cert/data)')
    args = parser.parse_args(argv)
    fails, lines, per_file = [], [], {}
    for name in FILES:
        path = args.data / 'triangles' / name
        cert = json.loads(path.read_text())
        digest = hashlib.sha256(path.read_bytes()).hexdigest()
        per_file[name] = (len(cert['triangles']), digest)
        for t in cert['triangles']:
            lines.append((int(t['n']), Fraction(t['a']), Fraction(t['b']),
                          Fraction(t['c']), name))
    refused = [n for n, a, b, c, _ in lines if not holds(n, a, b, c)]
    small = [int(x) for x in (args.data / 'range3' / 'r1' /
                              'small.txt').read_text().split()]
    named = [n for n, *_ in lines]
    twice = sorted({n for n in named if named.count(n) > 1})
    missing = sorted(set(small) - set(named))
    extra = sorted(set(named) - set(small))
    tset = set(targets.targets().tolist())
    outside = sorted(set(small) - tset)
    for name, (count, digest) in per_file.items():
        print(f'{name}: {count} triangles, SHA-256 {digest}')
    print(f'triangles: {len(lines)}; refused: {len(refused)}')
    print(f'small numbers: {len(small)}; without a triangle: '
          f'{len(missing)}; named twice: {len(twice)}; '
          f'not small: {len(extra)}; outside the targets: {len(outside)}')
    integral = sorted(n for n, a, b, c, _ in lines
                      if a.denominator == b.denominator == c.denominator == 1)
    print(f'triangles with integer sides: {len(integral)}: '
          f'{", ".join(map(str, integral))}')
    longest = max(lines, key=lambda t: max(digits(q) for q in t[1:4]))
    width = max(digits(q) for q in longest[1:4])
    print(f'longest side as printed: {width} characters, at n = '
          f'{longest[0]}')
    for n, a, b, c, name in lines:
        if n in (20002710, 20863254):
            print(f'n = {n}: a = {a}, b = {b}, c = {c}')
    if refused or missing or twice or extra or outside:
        fails.append('coverage or a refused triangle')
    print('FAIL: ' + '; '.join(fails) if fails else 'PASS')
    return 1 if fails else 0


if __name__ == '__main__':
    sys.exit(main())
