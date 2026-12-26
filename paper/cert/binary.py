#!/usr/bin/env python3
"""Facts about the run's binary that the floating-point lemmas use.

    python3 binary.py [-b data/range3/bin/cn_l1]

Prints the compiler named in the ELF .comment section, and counts in the
disassembly (objdump -d, GNU or LLVM) the fused multiply-add instructions,
which must be absent, and the x87 instructions that load and store 80-bit
values (fldt, fstpt), which show the long double accumulator. Exits 1 if
an FMA instruction is found or objdump is missing.
"""
# Standard Library
import argparse
import collections
import hashlib
import re
import shutil
import subprocess
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
FMA = re.compile(r'^v?f(n)?m(add|sub)(sub|add)?\d*[ps][sd]$')


def comment(data):
    """The NUL-separated strings of the .comment section that name GCC."""
    return sorted({m.group(0).decode() for m in
                   re.finditer(rb'GCC: \([^)\x00]*\) [0-9.]+', data)})


def mnemonics(path):
    tool = shutil.which('objdump')
    if tool is None:
        return None
    out = subprocess.run([tool, '-d', '--no-show-raw-insn', str(path)],
                         capture_output=True, text=True, check=True).stdout
    counts = collections.Counter()
    for line in out.splitlines():
        m = re.match(r'^\s+[0-9a-f]+:\s+([a-z][a-z0-9.]*)', line)
        if m:
            counts[m.group(1)] += 1
    return counts


def main():
    parser = argparse.ArgumentParser(description=__doc__.split('\n')[0])
    parser.add_argument('-b', '--binary', type=Path,
                        default=HERE / 'data/range3/bin/cn_l1',
                        help='the binary to inspect')
    args = parser.parse_args()
    data = args.binary.read_bytes()
    print(f'binary: {args.binary.name}, {len(data)} bytes, SHA-256 '
          f'{hashlib.sha256(data).hexdigest()}')
    for name in comment(data):
        print(f'compiler (.comment): {name}')
    counts = mnemonics(args.binary)
    if counts is None:
        print('objdump not found')
        return 1
    fma = sum(v for k, v in counts.items() if FMA.match(k))
    x87 = {k: v for k, v in sorted(counts.items())
           if k in ('fldt', 'fstpt', 'fadd', 'faddp')}
    print(f'instructions: {sum(counts.values())}; fused multiply-add: {fma}')
    print('x87 80-bit loads and stores and adds: '
          + ', '.join(f'{k} {v}' for k, v in x87.items()))
    print('SSE2 double arithmetic: ' + ', '.join(
        f'{k} {counts[k]}' for k in ('addsd', 'subsd', 'mulsd', 'divsd',
                                     'sqrtsd') if counts[k]))
    ok = fma == 0 and counts['fldt'] + counts['fstpt'] > 0
    print('PASS' if ok else 'FAIL')
    return 0 if ok else 1


if __name__ == '__main__':
    sys.exit(main())
