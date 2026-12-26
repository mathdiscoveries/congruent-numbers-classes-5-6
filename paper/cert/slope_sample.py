"""Rerun the slope program on a fixed sample of targets and compare.

The sample is fixed by the code, with no seed drawn at run time: the
200 rows of the range run with the least |l1|/B among those flagged
nonzero, the first 50 rows flagged small, and 400 further targets
chosen by a seeded generator (seed 20261126) spread evenly over the
38 value files.  The program `src/cn_l1.c` (the source the run used) is
built on this machine and run on the sample.  The C library here is not
the run's, so the two values may differ in their last digits; the check
is that for every sampled n

    |l1(here) - l1(run)| <= B(here) + B(run),

and that the two flags agree.

Usage: slope_sample.py [-b BINARY] [-j JOBS] [-o OUT]
Writes the sample's rows to cert/slope-sample.tsv and prints the summary
(cert/slope_sample.out).  Exits 1 on any failure.
"""

# Standard Library
import argparse
import subprocess
import sys
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

# Third Party
import numpy as np

# First Party
import table

HERE = Path(__file__).resolve().parent
SEED = 20261126


def sample(rows):
    nonzero = [r for r in rows if r[7] == 'nonzero']
    nonzero.sort(key=lambda r: abs(r[3]) / r[6])
    chosen = {r[0] for r in nonzero[:200]}
    chosen |= {r[0] for r in rows if r[7] == 'small'}.intersection(
        [r[0] for r in rows if r[7] == 'small'][:50])
    rng = np.random.default_rng(SEED)
    per_file = len(rows) // 38 + 1
    spread = set()
    for i in range(38):
        block = rows[i * per_file:(i + 1) * per_file]
        for j in rng.choice(len(block), size=11, replace=False):
            spread.add(block[int(j)][0])
    chosen |= set(sorted(spread - chosen)[:400])
    return sorted(chosen)


def build(binary):
    src = HERE / 'src' / 'cn_l1.c'
    subprocess.run(['cc', '-O2', '-o', str(binary), str(src), '-lm'],
                   check=True)


def run_chunk(binary, numbers):
    out = subprocess.run([str(binary), '-j', '1'], input='\n'.join(
        map(str, numbers)) + '\n', capture_output=True, text=True,
                         check=True)
    return out.stdout


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__.split('\n')[0])
    parser.add_argument('-b', '--binary', type=Path,
                        default=HERE / 'cn_l1.local',
                        help='where to build the program')
    parser.add_argument('-j', '--jobs', type=int, default=4,
                        help='processes to run at once (default 4)')
    parser.add_argument('-o', '--out', type=Path,
                        default=HERE / 'slope-sample.tsv',
                        help='the rows computed here')
    args = parser.parse_args(argv)
    rows = table.read_values(table.RUN)
    by_n = {r[0]: r for r in rows}
    numbers = sample(rows)
    build(args.binary)
    chunks = [numbers[i::args.jobs] for i in range(args.jobs)]
    with ThreadPoolExecutor(args.jobs) as pool:
        texts = list(pool.map(lambda c: run_chunk(args.binary, c), chunks))
    here = {}
    lines = []
    for text in texts:
        for line in text.splitlines():
            f = line.split('\t')
            if not f[0].isdigit():
                continue
            lines.append(line)
            here[int(f[0])] = f
    args.out.write_text('\n'.join(sorted(lines, key=lambda s: int(
        s.split('\t')[0]))) + '\n')
    off, flags_off, worst = [], [], 0.0
    for n in numbers:
        f = here.get(n)
        if f is None:
            off.append(n)
            continue
        l1, bound, flag = float(f[3]), float(f[6]), f[7]
        run = by_n[n]
        gap = abs(l1 - run[3])
        worst = max(worst, gap / (bound + run[6]))
        if gap > bound + run[6]:
            off.append(n)
        if flag != run[7]:
            flags_off.append(n)
    small = sum(1 for n in numbers if by_n[n][7] == 'small')
    print(f'sample: {len(numbers)} targets ({small} flagged small in the '
          f'run, {len(numbers) - small} nonzero)')
    print(f'computed here: {len(here)}')
    print(f'outside |difference| <= B(here) + B(run): {len(off)}')
    print(f'flags that differ: {len(flags_off)}')
    print(f'largest |difference| / (B(here) + B(run)): {worst:.3g}')
    ok = not off and not flags_off and len(here) == len(numbers)
    print('PASS' if ok else f'FAIL: {off[:5]} {flags_off[:5]}')
    return 0 if ok else 1


if __name__ == '__main__':
    sys.exit(main())
