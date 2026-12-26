"""Hermetic exact verification and number emitter for congruent-numbers-classes-5-6 (Draft 3).

Runs strictly inside `sandbox-exec` over read-only staged inputs under `inputs/`.
Never opens `.tex`, `.pdf`, `.toml`, or manuscript text.
"""

from __future__ import annotations

import decimal
from fractions import Fraction
import json
import lzma
import math
from pathlib import Path
import re
import sys
sys.dont_write_bytecode = True

HERE = Path(__file__).resolve().parent
INPUTS = HERE / 'inputs'
sys.path.insert(0, str(INPUTS))

import sharp  # noqa: E402
import sieve  # noqa: E402
from ouropen_emit import Emitter  # noqa: E402

# Triangle certificate bundles, in the order the triangle checker lists them
# (inputs/triangles.out lines '<name>.json: <k> triangles, SHA-256 <hex>').
TRI_FILES = tuple(
    line.split(':', 1)[0]
    for line in (INPUTS / 'triangles.out').read_text(encoding='utf-8').splitlines()
    if re.match(r'^[\w.-]+\.json: \d+ triangles, SHA-256 [0-9a-f]{64}$', line))
STANDARD_AXIOMS = frozenset({'propext', 'Classical.choice', 'Quot.sound'})
EPS = Fraction(4, 10 ** 14)


def is_valid_triangle(n: int, a: Fraction, b: Fraction, c: Fraction) -> bool:
    """Verify positive rational right triangle of area `n` and non-2-torsion curve point."""
    if not (a > 0 and b > 0 and c > 0):
        return False
    if a * a + b * b != c * c or a * b != 2 * n:
        return False
    x = n * (a + c) / b
    y = 2 * n * n * (a + c) / (b * b)
    return y != 0 and y * y == x ** 3 - n * n * x


def frac_str_len(q: Fraction) -> int:
    """Character length of reduced fraction string `num/den` (or `num` for integers)."""
    if q.denominator == 1:
        return len(str(q.numerator))
    return len(str(q.numerator)) + 1 + len(str(q.denominator))


def read_line(path: Path, pattern: str) -> tuple[str, ...]:
    """Extract first regex capture tuple from an archived checker transcript."""
    found = re.search(pattern, path.read_text(encoding='utf-8'), re.M)
    if not found:
        raise AssertionError(f'missing pattern {pattern!r} in {path.name}')
    return found.groups()


def parse_axioms(path: Path) -> dict[str, set[str]]:
    """Parse multiline `#print axioms` output into `{decl_suffix: axiom_set}`."""
    text = path.read_text(encoding='utf-8')
    out: dict[str, set[str]] = {}
    pat = re.compile(
        r"'CongruentNumbers\.([^']+)'\s+"
        r"(?:depends on axioms:\s*\[(.*?)\]|does not depend on any axioms)",
        re.S,
    )
    for m in pat.finditer(text):
        raw_axs = m.group(2)
        if raw_axs is None:
            out[m.group(1)] = set()
        else:
            out[m.group(1)] = {a.strip() for a in raw_axs.split(',') if a.strip()}
    return out


def verify_domain_and_run(e: Emitter) -> dict[str, object]:
    """Re-sieve `T(20M, 25M)`, families `A, B`, and stream all 38 compressed run files."""
    t_arr, a_arr, b_arr = sieve.targets_and_families()
    t_set = set(t_arr)
    a_set = set(a_arr)
    b_set = set(b_arr)

    e.check('families_in_T', a_set.issubset(t_set) and b_set.issubset(t_set))
    e.check('families_disjoint', len(a_set & b_set) == 0)

    t_c5 = sum(1 for n in t_arr if n % 8 == 5)
    t_c6 = sum(1 for n in t_arr if n % 16 == 6)
    t_total = len(t_arr)
    fam_a = len(a_arr)
    fam_b = len(b_arr)
    fam_tot = fam_a + fam_b
    fam_rest = t_total - fam_tot
    rest_5 = t_c5 - fam_a
    rest_6 = t_c6 - fam_b
    e.check('partition_classes', t_c5 + t_c6 == t_total and rest_5 + rest_6 == fam_rest)

    val_files = sorted((INPUTS / 'range3' / 'r1').glob('values-*.tsv.xz'))
    nz_5 = nz_6 = sm_5 = sm_6 = 0
    max_k = 0
    max_terms = 0
    min_printed_ratio = None
    min_printed_n = 0
    max_sm_ratio = 0.0
    max_sm_n = 0
    small_rows_n: list[int] = []
    seen_ns: list[int] = []
    sample_run_rows: dict[int, tuple[float, float, str]] = {}

    sample_here_lines = (INPUTS / 'slope-sample.tsv').read_text(encoding='utf-8').splitlines()
    sample_ns_set = {int(ln.split('\t')[0]) for ln in sample_here_lines if ln.strip()}
    min_nz_row_data: tuple[int, int, int, str] | None = None

    for vf in val_files:
        with lzma.open(vf, 'rt') as fh:
            head = fh.readline().split()
            e.check('tsv_header_' + vf.stem, head == ['n', 'K', 'terms', 'l1', 'tail', 'round', 'bound', 'flag', 'listed'])
            for line in fh:
                f = line.split()
                n = int(f[0])
                k = int(f[1])
                terms = int(f[2])
                l1_s = f[3]
                l1 = float(l1_s)
                bound = float(f[6])
                flag = f[7]
                seen_ns.append(n)
                if k > max_k:
                    max_k = k
                if terms > max_terms:
                    max_terms = terms
                if n in sample_ns_set:
                    sample_run_rows[n] = (l1, bound, flag)
                ratio = abs(l1) / bound
                if flag == 'nonzero':
                    if n % 8 == 5:
                        nz_5 += 1
                    else:
                        nz_6 += 1
                    if min_printed_ratio is None or ratio < min_printed_ratio:
                        min_printed_ratio = ratio
                        min_printed_n = n
                        min_nz_row_data = (n, k, terms, l1_s)
                else:
                    e.check('valid_small_flag_' + str(n), flag == 'small')
                    small_rows_n.append(n)
                    if n % 8 == 5:
                        sm_5 += 1
                    else:
                        sm_6 += 1
                    if ratio > max_sm_ratio:
                        max_sm_ratio = ratio
                        max_sm_n = n

    e.check('run_rows_match_T', seen_ns == t_arr)
    nz_tot = nz_5 + nz_6
    sm_tot = sm_5 + sm_6
    e.check('nonzero_small_partition', nz_5 + sm_5 == t_c5 and nz_6 + sm_6 == t_c6 and nz_tot + sm_tot == t_total)
    e.check('small_disjoint_from_AB', len(set(small_rows_n) & (a_set | b_set)) == 0)

    # Verify table.out & sharp check at minimum nonzero ratio row n = 24851413
    table_out = INPUTS / 'table.out'
    nz5_t, sm5_t = map(int, read_line(table_out, r'^class 5: nonzero (\d+), small (\d+)$'))
    nz6_t, sm6_t = map(int, read_line(table_out, r'^class 6: nonzero (\d+), small (\d+)$'))
    e.check('table_out_matches_tsv', (nz5_t, sm5_t, nz6_t, sm6_t) == (nz_5, sm_5, nz_6, sm_6))

    logs = sharp.run_logs(max_k, sharp.c_low(sieve.HI - 1))
    min_n, min_k, min_terms, min_l1_s = min_nz_row_data
    sharp_val = sharp.Dec(min_l1_s).copy_abs()
    sharp_b = sharp.sharp_bound(min_n, min_k, min_terms, sharp_val, logs)
    sharp_ratio_exact = sharp.DOWN.divide(sharp_val, sharp_b)
    least_sharp_s, min_sharp_n_s, b_sharp_printed_s = read_line(
        table_out,
        r'^least \|l1\|/B# among nonzero \(check 8\): ([0-9.]+) \(rounded down\) at n = (\d+), B# (?:<=|=) ([0-9.eE+-]+)$',
    )
    e.check('sharp_min_row_check', int(min_sharp_n_s) == min_n and sharp_ratio_exact >= sharp.Dec(least_sharp_s))
    e.check('sharp_b_upward', sharp.Dec(b_sharp_printed_s) >= sharp_b)
    least_sharp = float(least_sharp_s)
    inflation_floor = math.floor(least_sharp / 4)

    r5 = Fraction(round(sm_5 * 100000 / t_c5), 1000)
    r6 = Fraction(round(sm_6 * 100000 / t_c6), 1000)
    rt = Fraction(round(sm_tot * 100000 / t_total), 1000)
    ratio_ov = Fraction(round((sm_6 / t_c6) / (sm_5 / t_c5) * 100), 100)

    e.emit('T_total', t_total)
    e.emit('T_class5', t_c5)
    e.emit('T_class6', t_c6)
    e.emit('fam_a', fam_a)
    e.emit('fam_b', fam_b)
    e.emit('fam_total', fam_tot)
    e.emit('fam_rest', fam_rest)
    e.emit('rest_class5', rest_5)
    e.emit('rest_class6', rest_6)
    e.emit('nz_total', nz_tot)
    e.emit('nz_class5', nz_5)
    e.emit('nz_class6', nz_6)
    e.emit('sm_total', sm_tot, tex=f'{sm_tot:,}'.replace(',', '{,}'))
    e.emit('sm_class5', sm_5)
    e.emit('sm_class6', sm_6)
    e.emit('rate_5', f'{float(r5):.3f}')
    e.emit('rate_6', f'{float(r6):.3f}')
    e.emit('rate_total', f'{float(rt):.3f}')
    e.emit('rate_ratio', f'{float(ratio_ov):.2f}')
    e.emit('values_files', len(val_files))
    e.emit('K_max', max_k)
    log_k_up = float(logs[0].quantize(sharp.Dec('0.001'), rounding=decimal.ROUND_CEILING))
    e.check('logK_upward', sharp.Dec(str(log_k_up)) >= logs[0])
    e.emit('logK_max', log_k_up, fmt='.3f')
    e.emit('blocks_max', max_terms // sharp.BLOCK)
    printed_min_down = math.floor(min_printed_ratio * 10) / 10
    e.check('printed_min_downward', printed_min_down <= min_printed_ratio)
    e.emit('margin_printed_min', printed_min_down, tex=f'{printed_min_down:,.1f}'.replace(',', '{,}'))
    e.emit('margin_sharp_min', least_sharp, tex=f'{least_sharp:,.1f}'.replace(',', '{,}'))
    e.emit('margin_sharp_n', min_n)
    e.emit('margin_inflation', inflation_floor)
    sm_max_up = math.ceil(max_sm_ratio * 1e7) / 1e7
    e.check('sm_max_upward', max_sm_ratio <= sm_max_up)
    e.emit('sm_max_ratio', f'{sm_max_up:.7f}')
    e.emit('sm_max_ratio_n', max_sm_n)

    sha_lines = [ln for ln in (INPUTS / 'range3' / 'files.sha256').read_text(encoding='utf-8').splitlines() if ln.strip()]
    e.emit('archive_files', len(sha_lines))

    passed_pre = [ln for ln in (INPUTS / 'range3' / 'tests-gate.txt').read_text(encoding='utf-8').splitlines() if 'passed' in ln]
    prerun_n = int(re.search(r'(\d+)\s+passed', passed_pre[0]).group(1))
    e.check('prerun_tests_consistent', len(passed_pre) >= 1 and prerun_n > 0)
    e.emit('prerun_tests', prerun_n)

    res_meta = json.loads((INPUTS / 'range3' / 'r1' / 'result.json').read_text(encoding='utf-8'))
    wall_s = float(res_meta['values_seconds'])
    cores = int(res_meta['cores'])
    e.check('result_json_counts', int(res_meta['numbers']) == t_total and int(res_meta['small']) == sm_tot)
    core_h = round(cores * wall_s / 3600.0, 2)
    e.emit('range_cores', cores)
    e.emit('range_wall_s', wall_s, tex=f'{wall_s:,.1f}'.replace(',', '{,}'))
    e.emit('range_core_hours', core_h, fmt='.2f')

    ver_txt = (INPUTS / 'range3' / 'versions.txt').read_text(encoding='utf-8')
    debian_m = re.search(r'deb(\d+)u', ver_txt)
    gcc_m = re.search(r'^gcc\s+\d+:([0-9.]+)-', ver_txt, re.M)
    glibc_m = re.search(r'^libc6-dev(?::\S+)?\s+([0-9.]+)-', ver_txt, re.M)
    pari_gp_m = re.search(r'^pari-gp\s+([0-9.]+)-', ver_txt, re.M)
    pari_chk_nums = read_line(INPUTS / 'signs.out', r'^PARI \[(\d+),\s*(\d+),\s*(\d+)\]$')
    pari_chk_ver = '.'.join(pari_chk_nums)
    e.check('versions_parsed', all([debian_m, gcc_m, glibc_m, pari_gp_m, pari_chk_ver]))
    e.emit('debian_ver', debian_m.group(1), tex=debian_m.group(1))
    e.emit('gcc_ver', gcc_m.group(1), tex=gcc_m.group(1))
    e.emit('glibc_ver', glibc_m.group(1), tex=glibc_m.group(1))
    e.emit('pari_gp_ver', pari_gp_m.group(1), tex=pari_gp_m.group(1))
    e.emit('pari_chk_ver', pari_chk_ver, tex=pari_chk_ver)

    return {
        't_arr': t_arr,
        'small_rows_n': small_rows_n,
        'sample_here_lines': sample_here_lines,
        'sample_run_rows': sample_run_rows,
        'nz_tot': nz_tot,
        'sm_tot': sm_tot,
    }


def run_box1_verbatim(e: Emitter, expected_n: int) -> None:
    """Execute the exact Box 1 Python snippet verbatim inside the sandbox."""
    captured: list[str] = []

    def print(*args: object) -> None:
        captured.append(' '.join(str(v) for v in args))

    a, b, c = 437, 95484, 95485
    n = a * b // 2
    print(a*a + b*b == c*c, n, n % 16)
    print([d for d in range(2, 4568) if n % (d*d) == 0])
    x, y = n * (a + c), 2 * n * n * (a + c)
    print(y*y == x*x*x * b - n*n * x * b**3, y != 0)
    e.check('box1_verbatim_output', captured == [f'True {expected_n} {expected_n % 16}', '[]', 'True True'])


def verify_triangles_and_box(e: Emitter, ctx: dict[str, object]) -> None:
    """Verify all 1,406 rational triangles, Box 1 witness, and empirical subinterval rates."""
    small_txt_n = [int(x) for x in (INPUTS / 'range3' / 'r1' / 'small.txt').read_text(encoding='utf-8').split()]
    e.check('small_txt_equals_tsv_small', small_txt_n == ctx['small_rows_n'])

    all_tris = []
    bundle_counts = []
    lens = []
    int_tris = []
    for fn in TRI_FILES:
        d = json.loads((INPUTS / 'triangles' / fn).read_text(encoding='utf-8'))
        tris = d['triangles']
        bundle_counts.append(len(tris))
        for item in tris:
            n = int(item['n'])
            a = Fraction(item['a'])
            b = Fraction(item['b'])
            c = Fraction(item['c'])
            e.check('valid_triangle_' + str(n), is_valid_triangle(n, a, b, c))
            all_tris.append((n, a, b, c))
            lens.append(max(frac_str_len(a), frac_str_len(b), frac_str_len(c)))
            if a.denominator == 1 and b.denominator == 1 and c.denominator == 1:
                int_tris.append((n, int(a), int(b), int(c)))

    tri_ns = sorted(x[0] for x in all_tris)
    e.check('triangles_exact_cover_S', tri_ns == sorted(small_txt_n))

    int_tris.sort()
    box_n, box_a, box_b, box_c = int_tris[0]
    e.check('box_in_class6_squarefree', box_n % 16 == 6 and all(box_n % (d * d) != 0 for d in range(2, math.isqrt(box_n) + 1)))
    box_sq_lo = math.isqrt(box_n)
    box_sq_hi = box_sq_lo + 1
    e.check('box_sq_bounds', box_sq_lo * box_sq_lo <= box_n < box_sq_hi * box_sq_hi)
    run_box1_verbatim(e, box_n)

    lens_sorted = sorted(lens)
    max_item = max(all_tris, key=lambda it: max(frac_str_len(it[1]), frac_str_len(it[2]), frac_str_len(it[3])))

    t_arr = ctx['t_arr']
    bins = []
    bin_ratios = []
    for m in range(20, 25):
        lo, hi = m * 1_000_000, (m + 1) * 1_000_000
        sub_c5 = sum(1 for n in t_arr if lo < n < hi and n % 8 == 5)
        sub_c6 = sum(1 for n in t_arr if lo < n < hi and n % 16 == 6)
        k5 = sum(1 for n in tri_ns if lo < n < hi and n % 8 == 5)
        k6 = sum(1 for n in tri_ns if lo < n < hi and n % 16 == 6)
        bins.append(k5 + k6)
        bin_ratios.append(Fraction(k6 * sub_c5, sub_c6 * k5))
    e.check('bins_sum_S', sum(bins) == len(tri_ns))

    e.emit('box_n', box_n)
    e.emit('box_n_raw', box_n, tex=str(box_n))
    e.emit('box_a', box_a)
    e.emit('box_b', box_b)
    e.emit('box_c', box_c)
    e.emit('box_mod16', box_n % 16)
    e.emit('box_sq_lo', box_sq_lo)
    e.emit('box_sq_hi', box_sq_hi)
    e.emit('tri_b1', bundle_counts[0])
    e.emit('tri_b2', bundle_counts[1])
    e.emit('tri_b3', bundle_counts[2])
    e.emit('tri_int_count', len(int_tris))
    e.emit('tri_ex1_n', int_tris[1][0])
    e.emit('tri_ex2_n', int_tris[2][0])
    e.emit('tri_len_med', lens_sorted[len(lens_sorted) // 2])
    e.emit('tri_len_min', lens_sorted[0])
    e.emit('tri_len_max', lens_sorted[-1])
    e.emit('tri_len_max_n', max_item[0])
    for idx, cnt in enumerate(bins):
        e.emit(f'bin_{idx}', cnt)
    bin_ratio_min = math.floor(min(bin_ratios) * 100) / 100
    bin_ratio_max = math.ceil(max(bin_ratios) * 100) / 100
    e.check('bin_ratio_enclosure', bin_ratio_min <= min(bin_ratios) and max(bin_ratios) <= bin_ratio_max)
    e.emit('bin_ratio_min', bin_ratio_min, fmt='.2f')
    e.emit('bin_ratio_max', bin_ratio_max, fmt='.2f')


def verify_replays_and_lean(e: Emitter, ctx: dict[str, object]) -> None:
    """Verify E_1 error budgets, PARI/SciPy/C replays, binary audit, and Stage-A Lean counts."""
    grid_rows = [ln for ln in (INPUTS / 'range3-grid' / 'grid-fma.tsv').read_text(encoding='utf-8').splitlines() if ln.strip() and not ln.startswith('#')]
    sse2_rows = [ln for ln in (INPUTS / 'range3-grid' / 'grid-sse2.tsv').read_text(encoding='utf-8').splitlines() if ln.strip() and not ln.startswith('#')]
    e.check('grid_row_count_match', len(grid_rows) == len(sse2_rows))
    grid_diffs = sum(1 for a, b in zip(grid_rows, sse2_rows) if a != b)
    e.emit('e1_grid_nodes', len(grid_rows))
    e.emit('bin_grid_diff', grid_diffs)

    g_tot_s, = read_line(INPUTS / 'e1_bound_grid.out', r'^total \(each line rounded up\)\s+(\S+)$')
    g_pct_s, = read_line(INPUTS / 'e1_bound_grid.out', r'^E1_ABS = 4e-14: HOLDS \(([0-9.]+)% of it, rounded up\)$')
    l_tot_s, = read_line(INPUTS / 'e1_bound_local.out', r'^total \(each line rounded up\)\s+(\S+)$')
    l_pct_s, = read_line(INPUTS / 'e1_bound_local.out', r'^E1_ABS = 4e-14: HOLDS \(([0-9.]+)% of it, rounded up\)$')
    log_n_s, log_ulp_s = read_line(INPUTS / 'e1_bound_local.out', r'measured on (\d+) values.*largest error ([0-9.]+) ulp')
    e.check('e1_below_eps', Fraction(g_tot_s) < EPS and Fraction(l_tot_s) < EPS)
    e.emit('e1_grid_mant', float(g_tot_s) * 1e14, fmt='.3f')
    e.emit('e1_grid_pct', float(g_pct_s), fmt='.1f')
    e.emit('e1_local_mant', float(l_tot_s) * 1e14, fmt='.3f')
    e.emit('e1_local_pct', float(l_pct_s), fmt='.1f')
    e.emit('log_sample_n', int(log_n_s))
    e.emit('log_max_ulp', log_ulp_s, tex=log_ulp_s)

    # 650-curve macOS C replay verified directly against compressed run TSV rows
    here_map = {}
    for line in ctx['sample_here_lines']:
        if line.strip():
            f = line.split('\t')
            here_map[int(f[0])] = (float(f[3]), float(f[6]), f[7])
    run_map = ctx['sample_run_rows']
    e.check('sample_650_coverage', set(here_map) == set(run_map))
    worst = 0.0
    sm_sample_n = 0
    for n, (l1, bnd, fl) in here_map.items():
        rl1, rbnd, rfl = run_map[n]
        gap = abs(l1 - rl1)
        e.check('sample_bound_' + str(n), gap <= bnd + rbnd and fl == rfl)
        if fl == 'small':
            sm_sample_n += 1
        worst = max(worst, gap / (bnd + rbnd))
    worst_up_mant = math.ceil(worst * 1e7 * 100) / 100
    e.check('sample_max_upward', worst <= worst_up_mant * 1e-7)
    e.emit('sample_n', len(here_map))
    e.emit('sample_nz_n', len(here_map) - sm_sample_n)
    e.emit('sample_sm_low', sm_sample_n)
    e.emit('sample_max_mant', f'{worst_up_mant:.2f}')

    indep_txt = (INPUTS / 'slope_indep.out').read_text(encoding='utf-8')
    pari_n_s, upper_s = read_line(
        INPUTS / 'slope_indep.out',
        r'^PARI lfun.*for the (\d+) squarefree n <= 400.*\(at most (\S+)\)$',
    )
    checked_curves = re.findall(r'^n = (\d+): direct sum', indep_txt, re.M)
    e.emit('indep_pari_n', int(pari_n_s))
    e.emit('indep_max_mant', float(upper_s) * 1e11, fmt='.3f')
    e.emit('indep_run_n', len(checked_curves))

    signs_n_s, signs_off_s = read_line(INPUTS / 'signs.out', r'targets checked:\s*(\d+).*off:\s*(\d+)')
    e.check('signs_all_ok', int(signs_n_s) == ctx['nz_tot'] + ctx['sm_tot'] and int(signs_off_s) == 0)

    c_curves_s, c_kmax_s, c_tot_s, c_off_s = read_line(
        INPUTS / 'coeffs.out',
        r'targets compared:\s*(\d+);\s*coefficients a_k,\s*1 <= k <= (\d+),\s*compared:\s*(\d+);\s*targets that differ:\s*(\d+)',
    )
    e.check('coeffs_zero_off', int(c_off_s) == 0 and int(c_curves_s) * int(c_kmax_s) == int(c_tot_s))
    e.emit('coeffs_curves', int(c_curves_s))
    e.emit('coeffs_kmax', int(c_kmax_s))
    e.emit('coeffs_total', int(c_tot_s))

    bin_ins_s, fma_s = read_line(INPUTS / 'binary.out', r'instructions:\s*(\d+);\s*fused multiply-add:\s*(\d+)')
    e.check('binary_zero_fma', int(fma_s) == 0)
    e.emit('bin_insns', int(bin_ins_s))

    rep_rows_s, rep_diff_s = read_line(
        INPUTS / 'range3-grid' / 'replay-compare.txt',
        r'^sse2-rosetta:\s*(\d+) rows compared,.*,\s*(\d+) differ$',
    )
    e.emit('replay_rows', int(rep_rows_s))
    e.emit('replay_sse2_diff', int(rep_diff_s))

    # Stage-A Lean receipt, axioms, and comparator audits
    ax = parse_axioms(INPUTS / 'lean' / 'axioms.out')
    receipt = json.loads((INPUTS / 'lean' / 'receipt.json').read_text(encoding='utf-8'))
    comp = json.loads((INPUTS / 'lean' / 'comparator.json').read_text(encoding='utf-8'))
    e.check('lean_receipt_pass', receipt.get('status') == 'PASS' and int(receipt.get('declarations_verified', 0)) == len(ax))
    e.check('lean_std_axioms_only', all(axs <= STANDARD_AXIOMS for axs in ax.values()))
    sanity_n = sum(1 for k in ax if k.startswith('Sanity.'))
    core_n = len(ax) - sanity_n
    chunks_n = len([fn for fn in receipt.get('per_file_sha256', {}) if '/Small/Chunk' in fn])
    witnesses_n = sum(1 for k in ax if k.startswith('witness_'))
    e.emit('lean_decls_total', len(ax))
    e.emit('lean_core_decls', core_n)
    e.emit('lean_sanity_decls', sanity_n)
    e.emit('lean_files', len(receipt.get('per_file_sha256', {})))
    e.emit('lean_comp_theorems', len(comp.get('theorem_names', [])))
    e.emit('lean_chunks', chunks_n)
    e.emit('witness_count', witnesses_n)


def main() -> None:
    e = Emitter()
    ctx = verify_domain_and_run(e)
    verify_triangles_and_box(e, ctx)
    verify_replays_and_lean(e, ctx)
    e.save()


if __name__ == '__main__':
    main()
