# Claims for `congruent-numbers-classes-5-6`

Informal statements extracted from the companion manuscript for statement-fidelity auditing of
`CongruentNumbers` (`Challenge.lean`, 26 compared theorems) and its outside-Lean trust boundary.

## Notation

* A natural number $n$ is *congruent* if there exist rational numbers $a, b, c > 0$ with
  $a^2 + b^2 = c^2$ and $ab/2 = n$.
* For $n \ge 1$, $E_n$ denotes the elliptic curve $y^2 = x^3 - n^2 x$ over $\mathbb{Q}$.
* $T$ (also denoted $T_{9a}$) is the set of the $759{,}923$ squarefree integers $n$ satisfying
  $20{,}000{,}000 < n < 25{,}000{,}000$ and either $n \equiv 5 \pmod 8$ or $n \equiv 6 \pmod{16}$.
* $S \subset T$ (`smallList`) is the strictly increasing list of the $1{,}406$ small-slope integers
  in `cert/data/range3/r1/small.txt`.
* $\varepsilon(n) := \text{\texttt{rootNumberSign}}\,n \in \{-1, +1\}$ denotes the mod-$8$ residue
  sign function defined to be $-1$ when $n \equiv 5, 6,$ or $7 \pmod 8$ and $+1$ otherwise
  (always written with argument $n$, distinct from the real per-term error parameter $\varepsilon$
  in Lemma 15 and the target budget constant $\varepsilon_{E_1}$ below).
  Identifying $\varepsilon(n)$ with the global root number $w(E_n)$ of $E_n$ for squarefree $n$ is
  the external Birch–Stephens (1966) theorem (cited via Elkies 2002 in the companion paper) and is
  not formalized in Lean.
* $u := \text{\texttt{unitRoundoff}} = 2^{-53}$, $\gamma_j(u) := \text{\texttt{highamGamma}}\,u\,j = j u / (1 - j u)$,
  $D := \text{\texttt{e1HalfStep}} = 1/256 + 2^{-47}$, $\varepsilon_{E_1} := \text{\texttt{e1Eps}} = 4 / 10^{14}$,
  $\text{\texttt{poly4}}\,t\,d := \sum_{j=0}^4 t_j d^j$,
  $\text{\texttt{horner4Rounded}}\,t\,d\,\delta$ is the 8-rounding degree-4 Horner evaluation of `poly4 t d`,
  $\text{\texttt{e1SevenPartBudget}}\,b_{\mathrm{table}}\,S_{\mathrm{horner}}\,b_{\mathrm{tail}} :=
  b_{\mathrm{table}} + D^5 / (5 \cdot 120) + \gamma_8(u) S_{\mathrm{horner}} +
  (3 / 2^{48} + (58 / 100) u) + (\gamma_5(u)(1 + \gamma_5(u)) + u) + 1 / 2^{61} + b_{\mathrm{tail}}$,
  $\rho(u, \beta) := \text{\texttt{roundRho}}\,u\,\beta = \gamma_{\beta+1}(u)(1 + \gamma_{1023}(u)) + \gamma_{1023}(u)$,
  and $R^\#(u, \varepsilon, W^*, A^*, \ell_1, \beta) := \text{\texttt{roundBound}}\,u\,\varepsilon\,W^*\,A^*\,\ell_1\,\beta =
  2 \rho(u, \beta)(1 + \gamma_3(u))(A^* + \varepsilon W^*) +
  2(\varepsilon(1 + \gamma_3(u)) W^* + \gamma_3(u) A^*) +
  (1 / 10^{16} + u (1 + 1 / 10^{16})) |\ell_1|$.

## Formalized Claims (26 Compared Theorems in `Challenge.lean`)

**Theorem 2 (`thm_exact`, main result — unconditional Lean 4 kernel certificate for $S$).**
Let $S$ be the $1{,}406$ integers listed in `smallList`. Then $S \subset T$, and for every
$n \in S$, $n$ is a congruent number and $E_n$ has a rational point $(x, y)$ with $y \neq 0$.
No hypothesis is required.

**Theorem 2a (`smallList_length`).**
The list $S$ (`smallList`) has exact length $1{,}406$.

**Theorem 2b (`smallList_sorted`).**
The list $S$ (`smallList`) is pairwise strictly increasing.

**Theorem 2c (`smallList_nodup`).**
The list $S$ (`smallList`) has no duplicate entries.

**Lemma 1 (`lem_bij`, elliptic-curve equivalence).**
For every integer $n \ge 1$, $n$ is congruent if and only if $E_n$ has a rational point $(x, y)$
with $y \neq 0$.

**Lemma 2 (`lem_ap`, three squares in arithmetic progression).**
For every integer $n \ge 1$, $n$ is congruent if and only if there exist positive rational numbers
$r, s, t$ such that $s^2 - r^2 = n$ and $t^2 - s^2 = n$.

**Lemma 3 (`lem_torsion`, classification of affine $2$-torsion).**
For every integer $n \ge 1$ and every rational point $(x, y)$ on $E_n$, we have $y = 0$ if and
only if $x \in \{0, n, -n\}$.

**Lemma 4 (`lem_scale`, square-factor invariance).**
For every $n \in \mathbb{N}$ and every integer $k \ge 1$, $n k^2$ is congruent if and only if $n$
is congruent.

**Remark 1a (`not_isCongruent_one`, Fermat's right-triangle theorem).**
The integer $1$ is not a congruent number.

**Remark 1b (`not_isCongruent_two`).**
The integer $2$ is not a congruent number.

**Section 2 Residue Sign Condition (`rootNumberSign_eq_neg_one_of_inT9aClass`).**
Every integer $n \in T$ satisfies the mod-$8$ residue sign condition $\varepsilon(n) = -1$ (that
is, $n \equiv 5$ or $6 \pmod 8$).

**Lemma 5 (`lem_flag`, error-margin soundness).**
Let $L, \tilde{L}, B \in \mathbb{R}$ satisfy $B \ge 0$, $|L - \tilde{L}| \le B$, and
$4B < |\tilde{L}|$. Then $L \neq 0$ and $3B < |L|$.

**Lemma 6 (`lem_partition`, finite-set partition assembly).**
Let $L, L' \colon \mathbb{N} \to \mathbb{R}$ satisfy the Gross–Zagier interface: for every
$n \ge 1$, if $L(n) = 0$ and $L'(n) \neq 0$, then $E_n$ has a rational point with $y \neq 0$.
Let $U, U_{\mathrm{nz}}, U_{\mathrm{sm}}$ be finite sets of natural numbers such that every
$n \in U$ has $n \ge 1$ and $U \subseteq U_{\mathrm{nz}} \cup U_{\mathrm{sm}}$. Suppose that
every $n \in U_{\mathrm{nz}}$ admits $\tilde{L}, B \in \mathbb{R}$ with $L(n) = 0$, $B \ge 0$,
$|L'(n) - \tilde{L}| \le B$, and $4B < |\tilde{L}|$, and that every $n \in U_{\mathrm{sm}}$
passes the verified triangle checker `checkTriangleCert`. Then every $n \in U$ is congruent and
has a rational point on $E_n$ with $y \neq 0$.

**Analytic-Slope Bridge on $T$ (`t9a_congruent_of_inT9aClass_slope`).**
For any $n \in T$, given the residue-sign vanishing interface (for every squarefree integer $m$
with $\varepsilon(m) = -1$, $L(m) = 0$; discharging this for the true $L$-function requires both
the external Birch–Stephens root-number formula and the functional equation), the Gross–Zagier
interface, and real numbers $\tilde{L}, B$ with $B \ge 0$, $|L'(n) - \tilde{L}| \le B$, and
$4B < |\tilde{L}|$, the integer $n$ is congruent and $E_n$ has a rational point $(x, y)$ with
$y \neq 0$.

**Triangle Checker Soundness (`checkTriangleCert_sound`).**
For any natural number $n$ and rational right-triangle certificate `cert`, if
`checkTriangleCert n cert = true`, then $n$ is congruent.

**Triangle Checker Elliptic Soundness (`checkTriangleCert_elliptic`).**
For any natural number $n$ and rational right-triangle certificate `cert`, if
`checkTriangleCert n cert = true`, then $E_n$ has a rational point $(x, y)$ with $y \neq 0$.

**Proposition 3 (`prop_witnesses`, eight record witnesses certified independently).**
Each of the eight integers $20002710$, $20450390$, $20863254$, $20300694$, $20723701$, $21209893$,
$22330205$, and $24424646$ lies in $T$, is congruent, and admits a rational point on $E_n$ with
$y \neq 0$.

**Higham Product Rounding Bound (`higham_prod_error_bound`).**
For any $j \in \mathbb{N}$, real $u \ge 0$ with $j u < 1$, and perturbations
$\delta \colon \mathbb{N} \to \mathbb{R}$ with $|\delta_i| \le u$ for all $i < j$,
$|\prod_{i < j} (1 + \delta_i) - 1| \le \gamma_j(u)$.

**Higham Sequential Summation Bound (`higham_seq_sum_error_bound`).**
For any $n \in \mathbb{N}$, real $u \ge 0$ with $n u < 1$, and sequences
$x, s \colon \mathbb{N} \to \mathbb{R}$ satisfying $s_1 = x_0$ and
$|s_{i+1} - (s_i + x_i)| \le u |s_i + x_i|$ for all $1 \le i \le n$,
$|s_{n+1} - \sum_{i=0}^n x_i| \le \gamma_n(u) \sum_{i=0}^n |x_i|$.

**Degree-4 Horner Rounding Bound (`horner4_rounding_bound`).**
For any reals $u, d$ with $u \ge 0$ and $8 u < 1$, coefficients $t \colon \mathrm{Fin}\,5 \to \mathbb{R}$,
and eight rounding perturbations $\delta \colon \mathrm{Fin}\,8 \to \mathbb{R}$ with
$|\delta_i| \le u$, the rounded degree-4 Horner value satisfies
$|\text{\texttt{horner4Rounded}}\,t\,d\,\delta - \sum_{j=0}^4 t_j d^j| \le \gamma_8(u) \sum_{j=0}^4 |t_j| |d|^j$.

**Lemma 14 Evaluation-Branch Propagation (`lem_eone_propagation_under_48`).**
For real scalars $x_{\mathrm{ex}}, \hat{x}, x_g, \widehat{dx}, b_{\mathrm{table}}, S_{\mathrm{horner}}, b_{\mathrm{tail}}, \mathrm{Ein}_{\mathrm{eval}}, \mathrm{Ein}_{\hat{x}}, E_{1,\hat{x}}, E_{1,\mathrm{ex}}, \gamma_{\mathrm{ex}}, \hat{\gamma}, \mathrm{log}_{c,\hat{}}, \mathrm{log}_k, \mathrm{log}_{\hat{x}}, \mathrm{fl\_log}_c, \mathrm{fl\_log}_k, g_0, \widehat{L} \in \mathbb{R}$, $\delta_x \colon \mathbb{N} \to \mathbb{R}$, $t, c_{\mathrm{tay}} \colon \mathrm{Fin}\,5 \to \mathbb{R}$, and $\delta_h \colon \mathrm{Fin}\,8 \to \mathbb{R}$ satisfying: $0 < x_{\mathrm{ex}}$, $\hat{x} = x_{\mathrm{ex}} \prod_{i < 5} (1 + \delta_{x,i})$, $|\delta_{x,i}| \le u$ for all $i < 5$, $|\widehat{dx}| \le D$, $|\widehat{dx} - (\hat{x} - x_g)| \le 1 / 2^{61}$, $|\delta_{h,i}| \le u$ for all $i \in \mathrm{Fin}\,8$, $\sum_{j=0}^4 |t_j - c_{\mathrm{tay},j}| D^j \le b_{\mathrm{table}}$, $\sum_{j=0}^4 |t_j| D^j \le S_{\mathrm{horner}}$, $0 \le b_{\mathrm{tail}}$, $E_{1,\hat{x}} = \mathrm{Ein}_{\hat{x}} - (\gamma_{\mathrm{ex}} + \mathrm{log}_{\hat{x}})$, $|\text{\texttt{poly4}}\,c_{\mathrm{tay}}\,\widehat{dx} - \mathrm{Ein}_{\mathrm{eval}}| \le |\widehat{dx}|^5 / (5 \cdot 120)$, $|\mathrm{Ein}_{\mathrm{eval}} - \mathrm{Ein}_{\hat{x}}| \le |\widehat{dx} - (\hat{x} - x_g)|$, $|E_{1,\hat{x}} - E_{1,\mathrm{ex}}| \le |\hat{x} - x_{\mathrm{ex}}| / \min(x_{\mathrm{ex}}, \hat{x})$, $|\mathrm{log}_{\hat{x}} - (\mathrm{log}_{c,\hat{}} + \mathrm{log}_k)| \le u$, $|\mathrm{fl\_log}_c - \mathrm{log}_{c,\hat{}}| \le 1 / 2^{48}$, $|\hat{\gamma} - \gamma_{\mathrm{ex}}| \le (58 / 100) u$, $|g_0 - (\hat{\gamma} + \mathrm{fl\_log}_c)| \le 1 / 2^{49}$, $|\mathrm{fl\_log}_k - \mathrm{log}_k| \le 1 / 2^{48}$, and $|\widehat{L} - (g_0 + \mathrm{fl\_log}_k)| \le 1 / 2^{49}$, we have $|(\text{\texttt{horner4Rounded}}\,t\,\widehat{dx}\,\delta_h - \widehat{L}) - E_{1,\mathrm{ex}}| \le \text{\texttt{e1SevenPartBudget}}\,b_{\mathrm{table}}\,S_{\mathrm{horner}}\,b_{\mathrm{tail}}$.

**Lemma 14 Truncation-Branch Argument Bound (`lem_eone_tail_arg_bound`).**
For reals $x_{\mathrm{ex}}, \hat{x} \in \mathbb{R}$ and $\delta_x \colon \mathbb{N} \to \mathbb{R}$ with $0 < x_{\mathrm{ex}}$, $\hat{x} = x_{\mathrm{ex}} \prod_{i < 5} (1 + \delta_{x,i})$, $|\delta_{x,i}| \le u$ for all $i < 5$, and $48 \le \hat{x}$, we have $48 (1 - 6 u) \le x_{\mathrm{ex}}$ and $4799 / 100 < x_{\mathrm{ex}}$.

**Lemma 14 Grid Budget Verification (`lem_eone_budget_le_eps`).**
For reals $b_{\mathrm{table}}, S_{\mathrm{horner}}, b_{\mathrm{tail}} \in \mathbb{R}$ with $b_{\mathrm{table}} \le 1076 / 10^{18}$, $S_{\mathrm{horner}} \le 44485 / 10000$, and $b_{\mathrm{tail}} \le 3 / 10^{23}$, the seven-component budget satisfies $\text{\texttt{e1SevenPartBudget}}\,b_{\mathrm{table}}\,S_{\mathrm{horner}}\,b_{\mathrm{tail}} \le 1794 / 10^{17}$ and $\text{\texttt{e1SevenPartBudget}}\,b_{\mathrm{table}}\,S_{\mathrm{horner}}\,b_{\mathrm{tail}} \le \varepsilon_{E_1}$.

**Two-Level Block Summation Absolute Error Bound (`two_level_block_sum_error_bound`).**
For a finite index set $B \subset \mathbb{N}$, functions $E_{\mathrm{blk}}, M_{\mathrm{blk}}, S_{\mathrm{blk}} \colon \mathbb{N} \to \mathbb{R}$, and reals $S, \gamma_{\mathrm{in}}, \gamma_{\mathrm{out}} \in \mathbb{R}$ with $0 \le \gamma_{\mathrm{out}}$, $|E_{\mathrm{blk}}(b)| \le M_{\mathrm{blk}}(b)$ and $|S_{\mathrm{blk}}(b) - E_{\mathrm{blk}}(b)| \le \gamma_{\mathrm{in}} M_{\mathrm{blk}}(b)$ for all $b \in B$, and $|S - \sum_{b \in B} S_{\mathrm{blk}}(b)| \le \gamma_{\mathrm{out}} \sum_{b \in B} |S_{\mathrm{blk}}(b)|$, we have $|S - \sum_{b \in B} E_{\mathrm{blk}}(b)| \le (\gamma_{\mathrm{out}} (1 + \gamma_{\mathrm{in}}) + \gamma_{\mathrm{in}}) \sum_{b \in B} M_{\mathrm{blk}}(b)$.

**Lemma 15 Rounding-Error Propagation (`lem_round_propagation`).**
For a finite index set $I \subset \mathbb{N}$, $\beta \in \mathbb{N}$, reals $u, \varepsilon, W^*, A^*, S, d, \ell_1 \in \mathbb{R}$, and functions $\chi, w, E, v, \theta, t \colon \mathbb{N} \to \mathbb{R}$ satisfying $0 \le u$, $1023 u < 1$, $(\beta + 1) u < 1$, $0 \le \varepsilon$, $|\chi_k| \le 1$, $0 \le E_k$, $|v_k - E_k| \le \varepsilon$, $|\theta_k| \le \gamma_3(u)$, and $t_k = \chi_k w_k v_k (1 + \theta_k)$ for all $k \in I$, together with $\sum_{k \in I} |w_k| \le W^*$, $\sum_{k \in I} |w_k| E_k \le A^*$, $|S - \sum_{k \in I} t_k| \le \rho(u, \beta) \sum_{k \in I} |t_k|$, $|d - 2 S| \le u |d|$, and $|\ell_1 - d| \le (1 / 10^{16}) |\ell_1|$, we have $|\ell_1 - 2 \sum_{k \in I} \chi_k w_k E_k| \le R^\#(u, \varepsilon, W^*, A^*, \ell_1, \beta)$.

**Lemma 15 End-to-End Propagation from $E_k \le E_{\max}$ (`lem_round_of_e1_bound`).**
For a finite index set $I \subset \mathbb{N}$, $\beta \in \mathbb{N}$, reals $u, \varepsilon, W^*, E_{\max}, S, d, \ell_1 \in \mathbb{R}$, functions $\chi, w, E, v, t \colon \mathbb{N} \to \mathbb{R}$, and $\delta \colon \mathbb{N} \to \mathbb{N} \to \mathbb{R}$ satisfying $0 \le u$, $1023 u < 1$, $(\beta + 1) u < 1$, $0 \le \varepsilon$, $0 \le E_{\max}$, $|\chi_k| \le 1$, $0 \le E_k \le E_{\max}$, $|v_k - E_k| \le \varepsilon$, $|\delta_{k,i}| \le u$ for all $i < 3$, and $t_k = \chi_k w_k v_k \prod_{i < 3} (1 + \delta_{k,i})$ for all $k \in I$, together with $\sum_{k \in I} |w_k| \le W^*$, $|S - \sum_{k \in I} t_k| \le \rho(u, \beta) \sum_{k \in I} |t_k|$, $|d - 2 S| \le u |d|$, and $|\ell_1 - d| \le (1 / 10^{16}) |\ell_1|$, we have $|\ell_1 - 2 \sum_{k \in I} \chi_k w_k E_k| \le R^\#(u, \varepsilon, W^*, E_{\max} W^*, \ell_1, \beta)$.

## Claims Outside Full Lean 4 Kernel Coverage (Documented in `CongruentNumbers/BARRIERS.md`)

**Theorem 1 (`thm_main`, analytic track on $T \setminus S$ under Hypothesis (H)).**
Assume Hypothesis (H) on the recorded C run: (a) every call to C `log` returned a binary64 value
within $1$ ulp of the exact natural logarithm, and (b) the startup Taylor table of
$\operatorname{Ein}$ matches `grid-fma.tsv`. Then every integer $n \in T$ is congruent, and for
each of the $758{,}517$ integers $n \in T \setminus S$, $L'(E_n, 1) \neq 0$ and $E_n(\mathbb{Q})$
contains a point of infinite order.

**Proposition 11 (`prop_chain`, modularity and Gross–Zagier chain).**
Let $n \ge 1$ be a squarefree integer with $n \equiv 5, 6,$ or $7 \pmod 8$. If
$L'(E_n, 1) \neq 0$, then $E_n(\mathbb{Q})$ contains a point of infinite order, and $n$ is
congruent.

**Proposition 12 (`prop_series`, rapidly convergent series for $L'(E_n, 1)$).**
Let $n \ge 1$ be squarefree with $n \equiv 5, 6,$ or $7 \pmod 8$. Then
$L'(E_n, 1) = 2 \sum_{k \ge 1} (\chi(k) a_k(E_1) / k) E_1(ck)$.

**Lemma 14 (`lem_eone`, exponential-integral evaluation bound — partial Lean propagation + external binary/libm/grid barrier + real-analysis inputs).**
Assume Hypothesis (H). For every $n \in T$ of the recorded run and every summed index $k$, the
computed exponential integral approximation satisfies $|v_k - E_1(ck)| \le 4 \cdot 10^{-14}$.
(The real-inequality 7-part error propagation and `grid-fma.tsv` budget check are proved in
pure-kernel Lean 4 via `lem_eone_propagation_under_48`, `lem_eone_tail_arg_bound`, and
`lem_eone_budget_le_eps`; binary disassembly, C `libm` `log`, 6,145-node grid auditing, and the
unformalized elementary exponential-integral real-analysis inputs — $E_1 = \operatorname{Ein} - \gamma - \log$,
the Taylor/Lipschitz bounds for $\operatorname{Ein}$ and $E_1$, and $E_1(x) \le 3 \cdot 10^{-23}$
for $x > 47.99$ — remain outside Lean, as detailed in `BARRIERS.md` §4.)

**Lemma 15 (`lem_round`, summation and rounding bound — partial Lean propagation + external binary/run-scale barrier + real-analysis inputs).**
Assume Hypothesis (H). For a number $n$ of the recorded run with truncation point $K$, summed term
count $m$, block count $\beta = \lfloor m / 1024 \rfloor$, printed value $\ell_1$, and bounds
$\lambda \ge \log K$ and $\mu \ge \log(1/c)$,
$|\ell_1 - 2 \sum_{k \le K} (\chi(k) a_k(E_1) / k) E_1(ck)| \le R^\#$.
(The real-arithmetic rounding, two-level block-summation, cast/printing, and $R^\#$ propagation
algebra are proved in pure-kernel Lean 4 via `two_level_block_sum_error_bound`,
`lem_round_propagation`, and `lem_round_of_e1_bound`; ELF binary disassembly, Hypothesis (H),
run-scale C execution, and the unformalized elementary real-analysis inputs — $0 \le E_1(ck) \le \mu + e^{-1}$,
the Lemma 14 analytic inputs, and the lattice-point weight bound $W^*$ — remain outside Lean, as
detailed in `BARRIERS.md` §5.)
