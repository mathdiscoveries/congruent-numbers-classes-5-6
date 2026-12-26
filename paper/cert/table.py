"""Read the slope table of the range run and check it row by row.

It imports sharp.py and targets.py of this directory and reads the run in
data/range3.
"""

# Standard Library
import argparse
import decimal
import hashlib
import lzma
import math
import sys
from pathlib import Path

# Third Party
import numpy as np

# First Party
import sharp

HERE = Path(__file__).resolve().parent
import targets

RUN = HERE / 'data' / 'range3'
TAU = 1e-6
MARGIN = 4.0
FOUR = decimal.Decimal(4)  # MARGIN, exactly, for check 8
VALUES = 38           # the values-*.tsv.xz files of the run


def tail_bound(c, k):
    """The tail bound of the paper's Lemma (truncation), at K = k."""
    r = math.sqrt(k)
    return (math.pi / 4 * math.exp(-c * k) / (k * r)
            * ((r + 2) ** 2 / c + (1 + 2 / r) / (c * c)))


def ceil_sci(val, digits=6):
    """Format positive Decimal in scientific notation rounded upward."""
    assert val > 0
    exp = val.adjusted()
    scaled = val.scaleb(-exp)
    q = decimal.Decimal(10) ** (-digits)
    mant = scaled.quantize(q, rounding=decimal.ROUND_CEILING)
    if mant >= 10:
        mant = (mant / 10).quantize(q, rounding=decimal.ROUND_CEILING)
        exp += 1
    out = f'{mant:.{digits}f}e{exp:+03d}'
    assert decimal.Decimal(out) >= val
    return out


def check_digests(run):
    """Every manifest entry must be deposited and match (a missing file
    counts as a difference)."""
    bad, seen = [], 0
    for line in (run / 'files.sha256').read_text().splitlines():
        digest, name = line.split(None, 1)
        path = run / name.removeprefix('./')
        seen += 1
        if (not path.exists()
                or hashlib.sha256(path.read_bytes()).hexdigest() != digest):
            bad.append(name)
    return seen, bad


def read_values(run):
    rows = []
    for i in range(VALUES):
        with lzma.open(run / 'r1' / f'values-{i:03d}.tsv.xz', 'rt') as fh:
            head = fh.readline().split()
            assert head == ['n', 'K', 'terms', 'l1', 'tail', 'round',
                            'bound', 'flag', 'listed'], head
            for line in fh:
                f = line.split()
                # the last field keeps l1 as printed (17 digits)
                rows.append((int(f[0]), int(f[1]), int(f[2]), float(f[3]),
                             float(f[4]), float(f[5]), float(f[6]), f[7],
                             int(f[8]), f[3]))
    return rows


def read_signs(run):
    out = []
    with lzma.open(run / 'r1' / 'sign.tsv.xz', 'rt') as fh:
        assert fh.readline().split() == ['n', 'N/n^2', 'root']
        for line in fh:
            n, ratio, root = line.split()
            out.append((int(n), int(ratio), int(root)))
    return out


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__.split('\n')[0])
    parser.add_argument('-r', '--run', type=Path, default=RUN,
                        help='the run folder (default ../../draft2/cert/data/range3)')
    args = parser.parse_args(argv)
    fails = []
    seen, bad = check_digests(args.run)
    print(f'digests: {seen} deposited files checked, {len(bad)} differ')
    fails += [f'digest {b}' for b in bad]

    rows = read_values(args.run)
    print(f'values files: {VALUES}')
    want = targets.targets()
    got = np.array([r[0] for r in rows], dtype=np.int64)
    if got.size != want.size or not np.array_equal(got, want):
        fails.append('rows are not exactly the target set in order')
    print(f'rows: {len(rows)}; targets: {want.size}; '
          f'equal in order: {np.array_equal(got, want)}')

    counts, flag_off, bsum_off, tail_off = {}, [], [], []
    least_nonzero = (math.inf, 0)
    greatest_small = (0.0, 0)
    max_log_k = 0.0
    small = []
    sharp_off, least_sharp, max_blocks = [], (math.inf, 0), 0
    k_max = max(r[1] for r in rows)
    c_min = min(sharp.c_low(max(r[0] for r in rows if r[0] % 2 == p))
                for p in (0, 1))
    logs = sharp.run_logs(k_max, c_min)
    for n, k, terms, l1, tail, rnd, bound, flag, listed, printed in rows:
        max_blocks = max(max_blocks, terms // 1024)
        cls = 5 if n % 8 == 5 else 6
        counts[(cls, flag)] = counts.get((cls, flag), 0) + 1
        ratio = abs(l1) / bound
        if (ratio > MARGIN) != (flag == 'nonzero') or flag not in (
                'nonzero', 'small'):
            flag_off.append(n)
        if abs(tail + rnd - bound) > 1e-3 * bound:
            bsum_off.append(n)
        root = math.sqrt(32.0) * n if n % 2 else 4.0 * n
        c = 2 * math.pi / root
        t = tail_bound(c, k)
        if abs(t - tail) > 1e-3 * tail or tail > TAU:
            tail_off.append(n)
        max_log_k = max(max_log_k, math.log(k))
        if flag == 'nonzero':
            least_nonzero = min(least_nonzero, (ratio, n))
            value = decimal.Decimal(printed)
            bsharp = sharp.sharp_bound(n, k, terms, value, logs)
            if not value.copy_abs() > sharp.UP.multiply(FOUR, bsharp):
                sharp_off.append(n)
            least_sharp = min(least_sharp,
                              (sharp.DOWN.divide(value.copy_abs(), bsharp), n,
                               bsharp))
        else:
            greatest_small = max(greatest_small, (ratio, n))
            small.append(n)
    for label, off in (('flag', flag_off), ('B = tail + round', bsum_off),
                       ('tail bound', tail_off),
                       ('|l1| > 4 B# (check 8)', sharp_off)):
        print(f'{label}: {len(off)} rows off')
        if off:
            fails.append(f'{label} off at {off[:5]}')

    signs = read_signs(args.run)
    sign_n = np.array([s[0] for s in signs], dtype=np.int64)
    sign_off = [n for n, ratio, root in signs
                if root != -1 or ratio != (32 if n % 2 else 16)]
    print(f'signs: {len(signs)} rows; equal to the targets: '
          f'{np.array_equal(np.sort(sign_n), want)}; off: {len(sign_off)}')
    if not np.array_equal(np.sort(sign_n), want) or sign_off:
        fails.append('sign file')

    listed = [int(x) for x in
              (args.run / 'r1' / 'small.txt').read_text().split()]
    print(f'small.txt: {len(listed)} numbers; equal to the small rows: '
          f'{listed == small}')
    if listed != small:
        fails.append('small.txt')

    fam = set(targets.family_a().tolist()) | set(targets.family_b().tolist())
    hit = sorted(set(small) & fam)
    print(f'small rows in family A or B: {len(hit)}')
    if hit:
        fails.append('a small row is in a classical family')

    nonzero = sum(v for (c, f), v in counts.items() if f == 'nonzero')
    print(f'nonzero: {nonzero}; small: {len(small)}')
    for cls in (5, 6):
        print(f'class {cls}: nonzero {counts.get((cls, "nonzero"), 0)}, '
              f'small {counts.get((cls, "small"), 0)}')
    least_nz_down = decimal.Decimal(str(least_nonzero[0])).quantize(
        decimal.Decimal('0.1'), rounding=decimal.ROUND_FLOOR)
    print(f'least |l1|/B among nonzero: {least_nz_down} '
          f'at n = {least_nonzero[1]}')
    great_sm_up = decimal.Decimal(str(greatest_small[0])).quantize(
        decimal.Decimal('0.0000001'), rounding=decimal.ROUND_CEILING)
    print(f'greatest |l1|/B among small: {great_sm_up} '
          f'at n = {greatest_small[1]}')
    print(f'first small: {small[0]}; last small: {small[-1]}')
    log_k_up = logs[0].quantize(decimal.Decimal('0.000001'),
                                rounding=decimal.ROUND_CEILING)
    e1_c_up = logs[1].quantize(decimal.Decimal('0.000001'),
                               rounding=decimal.ROUND_CEILING)
    print(f'run-wide bounds: log K_max <= {log_k_up} '
          f'(K_max = {k_max}), E_1(c) <= {e1_c_up}')
    ratio_down = least_sharp[0].quantize(decimal.Decimal('0.1'),
                                         rounding=decimal.ROUND_FLOOR)
    print(f'least |l1|/B# among nonzero (check 8): {ratio_down} '
          f'(rounded down) at n = {least_sharp[1]}, '
          f'B# <= {ceil_sci(least_sharp[2])}')
    max_log_k_up = decimal.Decimal(str(max_log_k)).quantize(
        decimal.Decimal('0.001'), rounding=decimal.ROUND_CEILING)
    print(f'greatest log K: {max_log_k_up}')
    print(f'most blocks of 1024 terms in a row: {max_blocks}')
    print('FAIL: ' + '; '.join(fails) if fails else 'PASS')
    return 1 if fails else 0


if __name__ == '__main__':
    sys.exit(main())
