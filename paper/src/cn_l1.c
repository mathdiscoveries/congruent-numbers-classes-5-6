/* cn_l1.c: the derivative at 1 of the L-function of the congruent
 * number curve E_n: y^2 = x^3 - n^2 x, with a bound on its own error.
 *
 * For squarefree n that leaves 5, 6 or 7 on division by 8 the sign of
 * the functional equation is -1, and (Cremona, Algorithms for Modular
 * Elliptic Curves, Proposition 2.13.1 with r = 1)
 *
 *     L'(E_n, 1) = 2 sum_{k >= 1} (a_k(E_n) / k) E_1(2 pi k / sqrt(N)),
 *
 * E_1 the exponential integral, N = 32 n^2 (n odd) or 16 n^2 (n even).
 * The coefficients: a_k(E_n) = chi(k) a_k(E_1), where a_k(E_1) is the
 * sum of a over the Gaussian integers a + bi of norm k with a odd, b
 * even and a + b = 1 (mod 4), so a_k(E_1) = 0 unless k = 1 (mod 4);
 * for such k, chi(k) = (k / m) (Jacobi) for n = m odd, and
 * chi(k) = (2 / k)(k / m) for n = 2m.
 *
 * The program sums the terms with k <= K and prints the sum with
 * three bounds: `tail`, on the terms left out; `round`, on the
 * floating-point error of the sum; and B = tail + round. The flag is
 * "nonzero" when |sum| > 4 B and "small" otherwise. t4-probe-1.md
 * derives both bounds.
 *
 * Usage: cn_l1 [-t TAU] [-j JOBS] < numbers   (one n per line)
 *        cn_l1 -x < xs        print E_1(x) for each x (the self-test)
 *        cn_l1 -a KMAX        print k and a_k(E_1) for odd k <= KMAX
 *        cn_l1 -g             print the E_1 table, exactly (cn_e1_bound.py)
 * Options (each has a one-letter and a long form):
 *   -t, --tau TAU    the tail bound to reach (default 1e-6)
 *   -j, --jobs JOBS  threads (default: all; needs OpenMP)
 *   -x, --exp1       the E_1 self-test
 *   -a, --coeffs K   the coefficient listing
 *   -g, --grid       the E_1 table: g and its five entries in C's %a
 *   -h, --help       this text
 * Build: gcc -O2 -fopenmp -o cn_l1 cn_l1.c -lm (without -fopenmp it
 * runs on one thread).
 */
#include <getopt.h>
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#ifdef _OPENMP
#include <omp.h>
#endif

#define EULER 0.57721566490153286061
#define PI 3.14159265358979323846
#define XMAX 48          /* E_1 is taken as 0 past this (below 4e-23) */
#define HINV 128         /* grid points per unit */
#define NGRID (XMAX * HINV + 1)
#define U 1.1102230246251565e-16 /* 2^-53 */
#define E1_ABS 4e-14     /* bound on the error of one E_1 value */
#define BLOCK 1024
#define MARGIN 4.0
/* The largest n taken: 2.5 x 10^7 since charter version 14 (T9a;
 * 2 x 10^7 before). t4-eps-1.md part 4 needs |log c| < 32 and
 * log k < 32, which cn_e1_range.py checks for this top. */
#define N_TOP 25000000UL

static double ein_tab[NGRID][5]; /* Ein^(j)(x_g) / j!, j = 0..4 */

/* E_1(x) for x >= 1, by the continued fraction (modified Lentz). */
static double e1_cf(double x)
{
    double b = x + 1.0, c = 1e300, d = 1.0 / b, h = d;
    for (int i = 1; i <= 2000; i++) {
        double an = -(double)i * i;
        b += 2.0;
        d = 1.0 / (an * d + b);
        c = b + an / c;
        double del = c * d;
        h *= del;
        if (fabs(del - 1.0) < 1e-16)
            break;
    }
    return h * exp(-x);
}

/* Ein(x) = int_0^x (1 - e^-t) / t dt = E_1(x) + log(x) + EULER. */
static double ein_direct(double x)
{
    if (x <= 1.0) {
        double term = x, sum = x;
        for (int m = 2; m < 60; m++) {
            term *= -x / m;
            sum += term / m;
        }
        return sum;
    }
    return e1_cf(x) + log(x) + EULER;
}

/* int_0^1 t^(j-1) e^(-xt) dt = e^-x sum_m x^m / (j (j+1) .. (j+m)):
 * every term positive. Ein^(j)(x) is (-1)^(j-1) times this. */
static double ij(int j, double x)
{
    double term = 1.0 / j, sum = term;
    for (int m = 1; m < 4000; m++) {
        term *= x / (j + m);
        sum += term;
        if (term < 1e-18 * sum)
            break;
    }
    return exp(-x) * sum;
}

static void init_ein(void)
{
    static const double fact[5] = {1, 1, 2, 6, 24};
    for (int g = 0; g < NGRID; g++) {
        double x = (double)g / HINV;
        ein_tab[g][0] = ein_direct(x);
        for (int j = 1; j <= 4; j++)
            ein_tab[g][j] = ((j % 2) ? 1.0 : -1.0) * ij(j, x) / fact[j];
    }
}

/* Ein(x), 0 <= x < XMAX: Taylor's polynomial of degree 4 about the
 * nearest grid point; its truncation is at most (1/5)(1/256)^5/120. */
static inline double ein(double x)
{
    int g = (int)(x * HINV + 0.5);
    double dx = x - (double)g / HINV;
    const double *t = ein_tab[g];
    return t[0] + dx * (t[1] + dx * (t[2] + dx * (t[3] + dx * t[4])));
}

static double e1(double x)
{
    if (x >= XMAX)
        return 0.0;
    return ein(x) - (EULER + log(x));
}

/* The terms' table: k with a_k(E_1) != 0, a_k / k and log k. */
static uint32_t *tk;
static double *tw, *tl;
static size_t nt;

static int32_t *coeffs(uint32_t kmax)
{
    size_t len = (size_t)kmax / 4 + 1;
    int32_t *a = calloc(len, sizeof *a);
    if (!a) {
        fprintf(stderr, "cn_l1: no memory for %zu coefficients\n", len);
        exit(3);
    }
    long top = (long)sqrt((double)kmax) + 1;
    for (long x = -top; x <= top; x++) {
        if (!(x & 1))
            continue;
        /* b = 0 (mod 4) when x = 1 (mod 4), b = 2 (mod 4) otherwise */
        long b0 = (((x % 4) + 4) % 4 == 1) ? 0 : 2;
        for (long b = b0; x * x + b * b <= (long)kmax; b += 4) {
            long k = x * x + b * b;
            a[(k - 1) / 4] += (int32_t)(b ? 2 * x : x); /* b and -b */
        }
    }
    return a;
}

static void init_terms(uint32_t kmax)
{
    int32_t *a = coeffs(kmax);
    size_t len = (size_t)kmax / 4 + 1, count = 0;
    for (size_t i = 0; i < len; i++)
        count += a[i] != 0;
    tk = malloc(count * sizeof *tk);
    tw = malloc(count * sizeof *tw);
    tl = malloc(count * sizeof *tl);
    if (!tk || !tw || !tl) {
        fprintf(stderr, "cn_l1: no memory for %zu terms\n", count);
        exit(3);
    }
    nt = 0;
    for (size_t i = 0; i < len; i++) {
        uint32_t k = (uint32_t)(4 * i + 1);
        if (!a[i] || k > kmax)
            continue;
        tk[nt] = k;
        tw[nt] = (double)a[i] / k;
        tl[nt] = log((double)k);
        nt++;
    }
    free(a);
}

/* The bound on 2 sum_{k > K} |a_k / k| E_1(c k); see t4-probe-1.md. */
static double tail_bound(double c, double K)
{
    double r = sqrt(K);
    return PI / 4 * exp(-c * K) / (K * r)
           * ((r + 2) * (r + 2) / c + (1 + 2 / r) / (c * c));
}

typedef struct {
    uint32_t n, K;
    uint64_t terms;
    double l1, tail, round, bound, seconds;
    int status; /* 0 nonzero, 1 small, 2 refused */
} Row;

static double now(void)
{
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return ts.tv_sec + 1e-9 * ts.tv_nsec;
}

static uint32_t k_for(uint32_t n, double tau, double *c_out)
{
    double root = (n % 2) ? sqrt(32.0) * n : 4.0 * n;
    double c = 2 * PI / root, T = 4.0;
    while (tail_bound(c, T / c) > tau)
        T += 0.125;
    *c_out = c;
    return (uint32_t)ceil(T / c);
}

/* jac[r] = (r / m) for 0 <= r < m; returns 0 if m is not squarefree. */
static int jacobi_table(uint32_t m, signed char *jac, signed char *leg)
{
    uint32_t rest = m;
    memset(jac, 1, m);
    for (uint32_t p = 3; rest > 1; p += 2) {
        if ((uint64_t)p * p > rest)
            p = rest;
        if (rest % p)
            continue;
        rest /= p;
        if (rest % p == 0)
            return 0;
        memset(leg, -1, p);
        leg[0] = 0;
        for (uint32_t i = 1; i <= p / 2; i++)
            leg[(uint64_t)i * i % p] = 1;
        for (uint32_t r = 0, q = 0; r < m; r++) {
            jac[r] = (signed char)(jac[r] * leg[q]);
            if (++q == p)
                q = 0;
        }
    }
    return 1;
}

static void do_n(Row *row, double tau, signed char *jac, signed char *leg)
{
    double t0 = now(), c;
    uint32_t n = row->n, m = (n % 2) ? n : n / 2;
    int even = !(n % 2), cls = n % 8;
    row->status = 2;
    if (n < 5 || (cls != 5 && cls != 6 && cls != 7)
        || !jacobi_table(m, jac, leg))
        return;
    uint32_t K = k_for(n, tau, &c);
    double g0 = EULER + log(c);
    long double S = 0, A = 0, W = 0;
    double s = 0, a = 0, w = 0;
    uint64_t terms = 0, blocks = 0;
    int fill = 0;
    for (size_t i = 0; i < nt && tk[i] <= K; i++) {
        uint32_t k = tk[i];
        int chi = jac[k % m];
        if (!chi)
            continue;
        if (even && (k & 7) == 5)
            chi = -chi;
        double x = c * k;
        double val = x < XMAX ? ein(x) - (g0 + tl[i]) : 0.0;
        double t = tw[i] * val;
        s += chi * t;
        a += fabs(t);
        w += fabs(tw[i]);
        terms++;
        if (++fill == BLOCK) {
            S += s;
            A += a;
            W += w;
            s = a = w = 0;
            fill = 0;
            blocks++;
        }
    }
    S += s;
    A += a;
    W += w;
    row->K = K;
    row->terms = terms;
    row->l1 = (double)(2 * S);
    row->tail = tail_bound(c, (double)K);
    row->round = 2 * ((BLOCK + blocks + 8) * U * (double)A
                      + E1_ABS * (double)W);
    row->bound = row->tail + row->round;
    row->status = fabs(row->l1) > MARGIN * row->bound ? 0 : 1;
    row->seconds = now() - t0;
}

static void usage(FILE *f)
{
    fputs("usage: cn_l1 [-t TAU] [-j JOBS] < numbers\n"
          "       cn_l1 -x < xs\n"
          "       cn_l1 -a KMAX\n"
          "       cn_l1 -g\n"
          "  -t, --tau TAU    the tail bound to reach (default 1e-6)\n"
          "  -j, --jobs JOBS  threads (default: all; needs OpenMP)\n"
          "  -x, --exp1       print E_1(x) for each x read\n"
          "  -a, --coeffs K   print k and a_k for odd k <= K\n"
          "  -g, --grid       print the E_1 table exactly (hex floats)\n"
          "  -h, --help       this text\n", f);
}

int main(int argc, char **argv)
{
    static const struct option longs[] = {
        {"tau", required_argument, 0, 't'},
        {"jobs", required_argument, 0, 'j'},
        {"exp1", no_argument, 0, 'x'},
        {"coeffs", required_argument, 0, 'a'},
        {"grid", no_argument, 0, 'g'},
        {"help", no_argument, 0, 'h'},
        {0, 0, 0, 0}};
    static const char *names[] = {"nonzero", "small", "refused"};
    double tau = 1e-6;
    int jobs = 0, mode = 0, opt;
    long amax = 0;
    while ((opt = getopt_long(argc, argv, "t:j:xa:gh", longs, 0)) != -1) {
        switch (opt) {
        case 't': tau = atof(optarg); break;
        case 'j': jobs = atoi(optarg); break;
        case 'x': mode = 1; break;
        case 'a': mode = 2; amax = atol(optarg); break;
        case 'g': mode = 3; break;
        case 'h': usage(stdout); return 0;
        default: usage(stderr); return 2;
        }
    }
    if (tau <= 0 || tau > 1 || jobs < 0 || (mode == 2 && amax < 1)) {
        usage(stderr);
        return 2;
    }
    init_ein();
    if (mode == 1) {
        double x;
        while (scanf("%lf", &x) == 1)
            printf("%.17g\t%.17g\n", x, e1(x));
        return 0;
    }
    if (mode == 3) {
        for (int g = 0; g < NGRID; g++)
            printf("%d\t%a\t%a\t%a\t%a\t%a\n", g, ein_tab[g][0],
                   ein_tab[g][1], ein_tab[g][2], ein_tab[g][3],
                   ein_tab[g][4]);
        return 0;
    }
    if (mode == 2) {
        int32_t *a = coeffs((uint32_t)amax);
        for (long k = 1; k <= amax; k += 2)
            printf("%ld\t%d\n", k, k % 4 == 1 ? a[(k - 1) / 4] : 0);
        free(a);
        return 0;
    }
    size_t count = 0, room = 1024;
    Row *rows = malloc(room * sizeof *rows);
    unsigned long v;
    uint32_t kmax = 1, mmax = 1;
    while (scanf("%lu", &v) == 1) {
        if (v < 1 || v > N_TOP) {
            fprintf(stderr, "cn_l1: n out of range: %lu\n", v);
            return 2;
        }
        if (count == room)
            rows = realloc(rows, (room *= 2) * sizeof *rows);
        memset(&rows[count], 0, sizeof *rows);
        rows[count].n = (uint32_t)v;
        double c;
        uint32_t K = k_for((uint32_t)v, tau, &c);
        if (K > kmax)
            kmax = K;
        if (v > mmax)
            mmax = (uint32_t)v;
        count++;
    }
    init_terms(kmax);
#ifdef _OPENMP
    if (jobs > 0)
        omp_set_num_threads(jobs);
#endif
#pragma omp parallel
    {
        signed char *jac = malloc(mmax + 1), *leg = malloc(mmax + 1);
        if (!jac || !leg) {
            fprintf(stderr, "cn_l1: no memory for the symbol tables\n");
            exit(3);
        }
#pragma omp for schedule(dynamic, 1)
        for (size_t i = 0; i < count; i++)
            do_n(&rows[i], tau, jac, leg);
        free(jac);
        free(leg);
    }
    printf("n\tK\tterms\tl1\ttail\tround\tbound\tflag\tseconds\n");
    for (size_t i = 0; i < count; i++) {
        Row *r = &rows[i];
        printf("%u\t%u\t%llu\t%.17g\t%.3e\t%.3e\t%.3e\t%s\t%.4f\n", r->n,
               r->K, (unsigned long long)r->terms, r->l1, r->tail,
               r->round, r->bound, names[r->status], r->seconds);
    }
    return 0;
}
