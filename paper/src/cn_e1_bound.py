"""A bound on the error of one E_1 value in cn_l1.c (the constant E1_ABS).

cn_l1 takes E_1(x) = Ein(x) - EULER - log(x), with Ein from a table of
its Taylor coefficients at the grid points g / 128 (0 <= g <= 6144),
evaluated by a degree-4 polynomial in dx = x - g / 128, |dx| <= 1/256.
This script bounds |ein(x) - Ein(x)| from four parts and adds the
errors of the logarithms and of x itself, as derived in
t4-eps-1.md (seven parts in all):

1. the table: every entry `cn_l1 -g` prints (or a saved copy of that
   output, -g), read exactly, against a reference computed from Ein's
   power series in Python's decimal at 80 digits, a finite check over
   all 6,145 x 5 entries; the reference itself is within REF_ERR =
   10^-30 of the exact value (see reference_in), and that is added to
   every entry's difference;
2. Taylor's remainder: |Ein^(5)| <= 1/5 on x >= 0, so at most
   (1/5) / 5! * D^5, where D = 1/256 + 2^-47 bounds |dx| (the index
   g = (int)(128 x + 0.5) is computed with one rounding of 128 x + 0.5,
   below 2^-40 for 128 x < 6144, so |128 x - g| <= 1/2 + 2^-40);
3. Horner's rounding: at most gamma_8 * sum_j |t_j| D^j, per grid
   point, from the table's own entries (each of the 8 operations of
   Horner's rule rounds once);
4. the logarithms and x: from the assumed accuracy of the C library's
   log (LOG_ULPS, Hypothesis (H)) and correctly rounded +, -, *, / and
   sqrt;
5. E_1 past XMAX, taken as 0: E_1(x) < e^-x / x at x >= 48 (1 - 6 u),
   bounded here in decimal arithmetic, not with the C library's exp;
6. the rounding of dx = fl(x - g / 128): exact for g = 0, and by
   Sterbenz's lemma (y / 2 <= x <= 2 y makes x - y a double) for g >= 2
   and for g = 1 with x >= 1/256; the one other double,
   x = 1/256 - 2^-61 (128 x + 0.5 = 1 - 2^-54 rounds to 1, ties to
   even), gets dx = -1/256, 2^-61 from x - 1/128, and 0 <= Ein' <= 1
   makes that at most 2^-61 in Ein.

Every part is an exact rational or an upward-rounded decimal, so the
total printed (rounded up to four digits) is an upper bound.

It prints each part and the total, then measures this machine's log
against an 80-digit one on a fixed sample (a measurement of the
assumption in part 4, not a proof of it). It exits 0 when the total is
at most E1_ABS and the measured log error is at most LOG_ULPS, 1
otherwise. The table differs between C libraries (it is built with
exp and log), so the check that counts is the one run on the box's
own build.

Usage:
    python3 -I cn_e1_bound.py -b ./cn_l1 [-l 20000] [-t 25000000]
    python3 -I cn_e1_bound.py -g grid.tsv [-l 0]   (a saved `cn_l1 -g`)
"""
# Standard Library
import argparse
import decimal
import math
import subprocess
import sys
from fractions import Fraction

E1_ABS = 4e-14          # cn_l1.c's constant
HINV = 128
XMAX = 48
U = 2.0 ** -53           # the unit roundoff: |fl(v) - v| <= U |v|
LOG_ULPS = 1.0          # assumed: libm's log within 1 ulp (t4-eps-1.md)
N_TOP = 10 ** 7         # T4's range ends below this
PREC = 80
REF_ERR = Fraction(1, 10 ** 30)   # bounds |reference - exact|, see reference_in
DX = Fraction(1, 256) + Fraction(1, 2 ** 47)   # bounds |dx|, see part 2
DX_ROUND = Fraction(1, 2 ** 61)   # the rounding of dx, see part 6


def init_context():
    out = decimal.Context(prec=PREC)
    return out


def reference(g, ctx):
    """Ein^(j)(g / 128) / j! for j = 0..4, as decimals."""
    with decimal.localcontext(ctx):
        return reference_in(g, ctx)


def reference_in(g, ctx):
    # The reference is within REF_ERR = 10^-30 of the exact value.
    # Rounding: each decimal operation (PREC = 80 digits) errs by at most
    # 10^-79 relatively; a term passes through at most m + 2 <= 402
    # roundings and each of at most 400 additions errs by 10^-79 of the
    # absolute sum, so sums[j] is off by at most 10^-76 times
    # sum_m |term_m| C(m, j) <= sum_m (2x)^m / m! = e^(2x).  For x >= 1
    # that is at most e^96 < 10^42, and dividing by x^j >= 1 keeps it
    # below 10^-34; for x < 1 the terms with m >= j carry x^j, so after
    # the division it is below 10^-76 e^2.  Truncation: past m > 4x + 20
    # the term ratio is below x/m < 1/4 and C(m + 1, j)/C(m, j) <= 22/18,
    # so the terms left sum to at most 0.45 |term| m^4, below 10^-70
    # min(x, 1)^4 by the stopping rule, and below 10^-70 after dividing
    # by x^j.
    if g == 0:
        return [decimal.Decimal(0)] + [
            ctx.divide((-1) ** (j + 1), j * math.factorial(j))
            for j in range(1, 5)]
    x = decimal.Decimal(g) / decimal.Decimal(HINV)
    sums = [decimal.Decimal(0)] * 5
    power, fact, m = decimal.Decimal(1), 1, 0
    # stop once the terms left, for every j, are below 10^-70 (above)
    tiny = decimal.Decimal(10) ** -(PREC - 10) * min(x, 1) ** 4
    while True:
        m += 1
        power = ctx.multiply(power, x)
        fact *= m
        term = ctx.divide(power, m * fact)
        if m % 2 == 0:
            term = -term
        for j in range(5):
            if m >= j:
                sums[j] = ctx.add(sums[j], term * math.comb(m, j))
        if m > 4 * x + 20 and abs(term) * m ** 4 < tiny:
            break
    return [ctx.divide(sums[j], x ** j) for j in range(5)]


def read_table(binary=None, grid=None):
    """The table, from `binary -g` or from a saved copy of its output."""
    if grid is not None:
        text = open(grid).read()
    else:
        text = subprocess.run([binary, '-g'], capture_output=True,
                              text=True, check=True).stdout
    rows = []
    for line in text.strip().split('\n'):
        parts = line.split('\t')
        rows.append((int(parts[0]), [float.fromhex(p) for p in parts[1:]]))
    if [g for g, _ in rows] != list(range(XMAX * HINV + 1)):
        raise ValueError('the table is not the grid 0..%d' % (XMAX * HINV))
    return rows


def table_errors(rows, ctx):
    """Per grid point, sum_j (|entry - reference| + REF_ERR) D^j, exactly."""
    worst, where, per_j = Fraction(0), None, [Fraction(0)] * 5
    for g, entries in rows:
        ref = reference(g, ctx)
        total = Fraction(0)
        for j in range(5):
            diff = abs(Fraction(entries[j]) - Fraction(ref[j])) + REF_ERR
            per_j[j] = max(per_j[j], diff)
            total += diff * DX ** j
        if total > worst:
            worst, where = total, g
    return worst, where, per_j


def horner_rounding(rows):
    u = Fraction(1, 2 ** 53)
    gamma = 8 * u / (1 - 8 * u)
    worst = max(sum(abs(Fraction(t)) * DX ** j
                    for j, t in enumerate(entries)) for _, entries in rows)
    return gamma * worst, worst


def log_errors():
    """The logarithms' part: fl(log c), EULER + log c, fl(log k) and
    g0 + log k, with c >= 2 pi / (sqrt(32) * N_TOP) and k * c < XMAX;
    an ulp at magnitude below 32 is 2^-48."""
    ulp32 = Fraction(1, 2 ** 48)
    u = Fraction(1, 2 ** 53)
    log_c = Fraction(LOG_ULPS) * ulp32  # |log c| < 32
    g0 = ulp32 / 2 + u * Fraction(58, 100)  # the sum's rounding; EULER's
    log_k = Fraction(LOG_ULPS) * ulp32  # log k < 32
    both = ulp32 / 2                    # g0 + log k, |.| < 32
    return log_c + g0 + log_k + both


def x_error():
    """E_1 at fl(c k) against E_1 at the exact 2 pi k / sqrt(N): the
    relative error of x is at most 5 roundings (PI, sqrt(32), * n, the
    division, * k), each at most U, and |E_1'(x)| x = e^-x <= 1; plus U
    for taking log c + log k for log of fl(c k)."""
    u = Fraction(1, 2 ** 53)
    rel = 5 * u / (1 - 5 * u)
    return rel * (1 + rel) + u


def past_xmax():
    """E_1(x) < e^-x / x for the x the program sends to 0: x-hat >= 48,
    so the exact c k >= 48 (1 - 6 u) > 47.99; e^-47.99 / 47.99 in
    decimal, moved up two units of its last digit."""
    with decimal.localcontext(decimal.Context(prec=30)) as ctx:
        top = ctx.next_plus(ctx.next_plus(decimal.Decimal('-47.99').exp()))
        return Fraction(top) / Fraction('47.99')


def log_sample(count, top=None):
    """A fixed sample of the arguments cn_l1 takes log of: k from 1 to
    2^31 spaced by ratio, and c = 2 pi / sqrt(N) for n up to N_TOP, each
    n with its own form of the root (sqrt(32) n odd, 4 n even).

    With a top (a job's own, as T9a's), c comes in pairs instead: at each
    of evenly spaced points m from 5 to top, the odd n and the even n at
    or just below m, each with its own root. So both forms, and with
    them the c of the odd targets, reach the top: the sampler without a
    top takes no odd n above 2 x 10^7 at top 2.5 x 10^7 (the record's
    98-R1). A count with an odd c part ends on one more odd n."""
    out = []
    for i in range(count // 2):
        out.append(float(int(2.0 ** (31.0 * i / (count // 2))) | 1))
    rest = count - count // 2
    if top is None:
        for i in range(rest):
            n = 5 + (N_TOP - 5) * i // rest
            root = math.sqrt(32.0) * n if n % 2 else 4.0 * n
            out.append(2 * math.pi / root)
        return out
    pairs = rest // 2
    for i in range(pairs):
        m = 5 + (top - 5) * i // max(pairs - 1, 1)
        odd, even = m - (1 - m % 2), m - m % 2
        out.append(2 * math.pi / (math.sqrt(32.0) * odd))
        out.append(2 * math.pi / (4.0 * even))
    if rest % 2:
        odd = top - (1 - top % 2)
        out.append(2 * math.pi / (math.sqrt(32.0) * odd))
    return out


def log_ulps(values, ctx):
    """The greatest |math.log(v) - ln(v)| in ulps of math.log(v)."""
    worst = 0.0
    with decimal.localcontext(ctx):
        for v in values:
            got = math.log(v)
            if got == 0.0:
                continue
            exact = decimal.Decimal(v).ln()
            err = abs(decimal.Decimal(got) - exact) / decimal.Decimal(
                math.ulp(got))
            worst = max(worst, float(err))
    return worst


def parts(binary=None, grid=None):
    """The seven parts, each an exact Fraction (an upper bound)."""
    ctx = init_context()
    rows = read_table(binary, grid)
    table, where, per_j = table_errors(rows, ctx)
    taylor = Fraction(1, 5) / 120 * DX ** 5
    horner, scale = horner_rounding(rows)
    out = [('table (worst grid point %d)' % where, table),
           ('Taylor remainder', taylor),
           ('Horner rounding (sum |t_j| D^j <= %.4f)' % float(scale),
            horner),
           ('logarithms (LOG_ULPS = %g)' % LOG_ULPS, log_errors()),
           ('x = fl(c k)', x_error()),
           ('dx = fl(x - g/128) at x = 1/256 - 2^-61', DX_ROUND),
           ('E_1 past XMAX', past_xmax())]
    return out, [float(p) for p in per_j]


def up4(value):
    """A Fraction printed with four significant digits, rounded up."""
    text = '%.3e' % float(value)
    while Fraction(text) < value:
        mant, exp = text.split('e')
        text = '%.3fe%s' % (float(mant) + 0.001, exp)
        text = '%.3e' % float(text)
    return text


def init_parser():
    ap = argparse.ArgumentParser(description=__doc__.split('\n\n')[0])
    src = ap.add_mutually_exclusive_group(required=True)
    src.add_argument('-b', '--binary', help='a built cn_l1')
    src.add_argument('-g', '--grid', help='a saved output of cn_l1 -g')
    ap.add_argument('-l', '--logs', type=int, default=20000,
                    help='how many log values to measure (default 20000)')
    ap.add_argument('-t', '--top', type=int, default=None,
                    help='the log sample takes c for odd and even n '
                    'up to this (default: n to 10^7 as they fall)')
    return ap


def main(argv=None):
    args = init_parser().parse_args(argv)
    out, per_j = parts(args.binary, args.grid)
    for name, value in out:
        print('%-46s %s' % (name, up4(value)))
    total = sum(v for _, v in out)
    print('%-46s %s' % ('total (each line rounded up)', up4(total)))
    print('largest table error per coefficient j = 0..4: %s'
          % ' '.join('%.2e' % p for p in per_j))
    holds = total <= Fraction('4e-14')   # E1_ABS, as a decimal
    print('E1_ABS = %.0e: %s (%.1f%% of it, rounded up)'
          % (E1_ABS, 'HOLDS' if holds else 'FAILS',
             math.ceil(1000 * total / Fraction('4e-14')) / 10))
    if args.logs == 0:
        print('log not measured (-l 0)')
        return 0 if holds else 1
    measured = log_ulps(log_sample(args.logs, args.top), init_context())
    if args.top is not None:
        print('log sample: c for n up to %d' % args.top)
    fits = measured <= LOG_ULPS
    print('log on this machine, measured on %d values (a measurement, '
          'not a bound): largest error %.6f ulp (rounded up); LOG_ULPS = '
          '%g: %s' % (args.logs, math.ceil(measured * 1e6) / 1e6, LOG_ULPS,
                      'HOLDS' if fits else 'FAILS'))
    return 0 if holds and fits else 1


if __name__ == '__main__':
    sys.exit(main())
