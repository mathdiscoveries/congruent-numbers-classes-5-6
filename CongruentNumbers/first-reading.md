# Blind first reading: `CongruentNumbers` (module `Challenge`)

Source read: `fidelity-packet.json` only. No proofs, doc comments, paper or ledger were available; nothing below draws on them.

## 1. Packet identity and counts

| Item | Value |
|---|---|
| Canonical JSON SHA-256 (sort_keys, compact separators, UTF-8) | `348e164564e971963319cdd36ff9732ddea879ba686c1cfceb0863214ae16d56` (recomputed, matches) |
| Raw file SHA-256 | `9e6650805ba7db1de8ed25f1df06e5000324d407f1c97a6b472a5a5116ff5e34` (recomputed, matches) |
| `kind` / `spec_module` | `ourotrix-fidelity-packet` / `Challenge` |
| Definitions / structures | 21 (20 `def`, 1 `structure`) |
| Theorems | 26 |
| Kernel footguns | 14 (12 `division_operator`, 2 `modulo_operator`) |

The full per-item readings are in `backtranslation.json` (21 definitions, 26 renderings, self-checked against the packet name sets).

## 2. Definitions (21)

### 2a. Classical congruent-number and curve predicates
- **`IsCongruent n`** (ℕ → Prop): ∃ a b c : ℚ, all > 0, a² + b² = c², a·b/2 = (n : ℚ). The division is by the literal 2 in ℚ, so there is no zero-denominator hazard. `IsCongruent 0` is false.
- **`IsThreeSquaresAP n`**: ∃ r s t : ℚ, all > 0, s² − r² = n and t² − s² = n. **Edge case:** it is true at n = 0 (r = s = t = 1).
- **`OnCurve n x y`**: y² = x³ − (n : ℚ)²·x in ℚ. Affine equation only: no projective closure and no Mathlib elliptic-curve structure.
- **`HasNonTwoTorsionPoint n`**: ∃ x y : ℚ, OnCurve n x y ∧ y ≠ 0. "Non-two-torsion" is written literally as `y ≠ 0`. There is no group law and no point at infinity. **Edge case:** it is true at n = 0 via (1, 1).

### 2b. Certificate structure and checker
- **`TriangleCert`**: six ℕ fields `pa qa pb qb pc qc`. The structure carries no invariants.
- **`checkTriangleCert n cert`** (Bool): returns true when all six fields are > 0, (pa·qb·qc)² + (pb·qa·qc)² == (pc·qa·qb)², and pa·pb == 2·n·qa·qb. The arithmetic is exact ℕ arithmetic with no subtraction or division. Taking a = pa/qa, b = pb/qb, c = pc/qc, the checks are exactly a² + b² = c² and ab/2 = n. The check can never pass at n = 0.

### 2c. Mod-8 sign and abstract `L, L'` interfaces
- **`rootNumberSign n`** (ℕ → ℤ): −1 if n % 8 ∈ {5, 6, 7}, else 1. It is **purely a mod-8 residue case split**, with no L-function, functional equation or analytic root number. `rootNumberSign 0 = 1`.
- **`RootNumberVanishing L`**: for an arbitrary L : ℕ → ℝ, ∀ n, Squarefree n → rootNumberSign n = −1 → L n = 0. L ≡ 0 satisfies it.
- **`GZKHypothesis L L'`**: for arbitrary L, L' : ℕ → ℝ, ∀ n ≥ 1, L n = 0 → L' n ≠ 0 → HasNonTwoTorsionPoint n. It is a hypothesis interface whose consequent is itself the arithmetic statement. No relation between L and L' is imposed (L' is not defined as a derivative of L).
- **`AnalyticSlopeCert L L' n`**: L n = 0 ∧ ∃ L'_approx B : ℝ, 0 ≤ B ∧ |L' n − L'_approx| ≤ B ∧ 4B < |L'_approx|. This is a numerical enclosure of L' n bounded away from 0, again for arbitrary L, L'.
- **`InT9aClass n`**: 20000000 < n < 25000000 (strict) ∧ Squarefree n ∧ (n % 8 = 5 ∨ n % 16 = 6). The second disjunct excludes n ≡ 14 (mod 16), and n ≡ 7 (mod 8) is not included.

### 2d. `smallList`
- A concrete `List ℕ`, printed as nested `have`-bindings that cons blocks of 5 or 6 literals onto a tail. A parser run in this seat reconstructed the evaluated list: **1406 entries, all distinct, strictly increasing, from 20002710 to 24997749.** Every entry satisfies the `InT9aClass` conditions by direct computation: squarefreeness by trial division, with 758 entries ≡ 5 (mod 8) and 648 entries ≡ 6 (mod 16). This agrees with `smallList_length`, `smallList_nodup` and `smallList_sorted`.

### 2e. Rounding and error-budget definitions (all over ℝ)
- **`unitRoundoff`** = 1/2^53. **`e1HalfStep`** = 1/256 + 1/2^47. **`e1Eps`** = (↑4)/(↑10)^14 = 4·10⁻¹⁴, where the Nat-cast literals are numerically ordinary reals.
- **`highamGamma u j`** = (j·u)/(1 − j·u), with j cast ℕ → ℝ. **Edge case:** when j·u = 1, Lean's x/0 = 0 gives the value 1/0 = 0. The brief describes this as 0/0, but the numerator is 1 in that case. The value is negative for j·u > 1. The definition has no guard; theorems supply j·u < 1, 8u < 1, 1023u < 1 and (β+1)u < 1 where needed. At u = unitRoundoff with j ∈ {5, 8} the denominator is positive.
- **`poly4 t d`** = Σ_{j<5} t_j d^j. **`horner4Rounded t d δ`** is Horner's rule with eight factors (1 + δ_i), one after each multiply and each add, in the order δ0…δ7 given in the packet. δ is an arbitrary real perturbation, so there is no IEEE semantics.
- **`e1SevenPartBudget b_table S_horner b_tail`** = b_table + e1HalfStep⁵/600 + γ₈(u)·S_horner + (3/2^48 + 0.58u) + (γ₅(u)(1 + γ₅(u)) + u) + 1/2^61 + b_tail, with u = 2⁻⁵³. It is affine and nondecreasing in each argument.
- **`roundRho u β`** = γ_{β+1}(u)(1 + γ_1023(u)) + γ_1023(u).
- **`roundBound u ε W* A* l1 β`** = 2ρ(1 + γ₃)(A* + εW*) + 2(ε(1 + γ₃)W* + γ₃A*) + (10⁻¹⁶ + u(1 + 10⁻¹⁶))·|l1|. The bound is a-posteriori because it contains |l1|.

## 3. Theorems (26)

### 3a. Classical congruent-number facts (unconditional)
- `congruent_iff_elliptic_point`: 1 ≤ n → (IsCongruent n ↔ HasNonTwoTorsionPoint n).
- `congruent_iff_three_squares_ap`: 1 ≤ n → (IsCongruent n ↔ IsThreeSquaresAP n).
  - **In both, `1 ≤ n` is necessary:** the right-hand predicates hold at 0 and IsCongruent 0 does not.
- `isCongruent_mul_sq_iff`: ∀ n, 1 ≤ k → (IsCongruent (n·k²) ↔ IsCongruent n).
- `not_isCongruent_one`, `not_isCongruent_two`: ¬IsCongruent 1, ¬IsCongruent 2.
- `two_torsion_classification`: for 1 ≤ n and OnCurve n x y, y = 0 ↔ x ∈ {0, n, −n}. **This is an affine `y = 0` classification only.** It says nothing about group order, the point at infinity, or the full torsion subgroup.

### 3b. Certificate soundness
- `checkTriangleCert_sound`: checker = true → IsCongruent n.
- `checkTriangleCert_elliptic`: checker = true → HasNonTwoTorsionPoint n.
- Both are one-directional and need no 1 ≤ n.

### 3c. Mod-8 sign and the conditional `L, L'` route
- `rootNumberSign_eq_neg_one_of_inT9aClass`: InT9aClass n → rootNumberSign n = −1. This is a residue fact, since n % 8 = 5 or n % 16 = 6 implies n % 8 ∈ {5, 6}.
- `lprime_flag_threshold_sound`: 0 ≤ B, |L'_true − L'_approx| ≤ B and 4B < |L'_approx| give L'_true ≠ 0 ∧ 3B < |L'_true|. It is a pure real inequality.
- `t9a_congruent_of_inT9aClass_slope`: for **arbitrary** L, L' : ℕ → ℝ, the hypotheses InT9aClass n, RootNumberVanishing L, GZKHypothesis L L' and an enclosure (0 ≤ B, |L' n − L'_approx| ≤ B, 4B < |L'_approx|) give IsCongruent n ∧ HasNonTwoTorsionPoint n.
  - **Flag:** the arithmetic content sits inside the hypothesis `GZKHypothesis`, and nothing ties L, L' to an actual L-function.
  - The hypotheses can all hold at a given n exactly when HasNonTwoTorsionPoint n already holds; for example, take L ≡ 0 and L' = the indicator of {n}.
  - So the theorem is a correct conditional reduction, but it certifies no specific n unconditionally.
- `t9a_finset_congruent_of_partition`: arbitrary L, L' and Finsets S ⊆ S_nonzero ∪ S_small with every n ∈ S ≥ 1.
  - The hypotheses are GZKHypothesis L L', AnalyticSlopeCert on S_nonzero, and a passing TriangleCert on S_small.
  - Every n ∈ S is then congruent and has a point with y ≠ 0.
  - The statement has no RootNumberVanishing and no InT9aClass, because `L n = 0` is put directly into AnalyticSlopeCert. The S_nonzero branch is conditional on the interface; the S_small branch is unconditional.

### 3d. Concrete list facts (unconditional)
- `smallList_length` (= 1406), `smallList_nodup`, `smallList_sorted` (strictly increasing). All three agree with this seat's parse.
- `small_set_certified`: every n ∈ smallList satisfies InT9aClass n ∧ IsCongruent n ∧ HasNonTwoTorsionPoint n.
  - This is concrete membership over 1406 explicit integers and uses no `L, L'` interface.
- `t9a_record_witnesses_certified`: the same triple for the 8-element literal list [20002710, 20450390, 20863254, 20300694, 20723701, 21209893, 22330205, 24424646].
  - The list is not sorted as written.
  - Five entries are ≡ 6 (mod 16) and three are ≡ 5 (mod 8).
  - All eight also appear in smallList.

### 3e. Floating-point error analysis (pure real statements about abstract quantities)
- `higham_prod_error_bound`: 0 ≤ u and j·u < 1 (strict), with |δ_i| ≤ u on range j, give |∏(1 + δ_i) − 1| ≤ γ_j(u).
- `higham_seq_sum_error_bound`: 0 ≤ u, n·u < 1, s 1 = x 0, and stepwise |s(i+1) − (s i + x i)| ≤ u|s i + x i| for 1 ≤ i ≤ n give |s(n+1) − Σ_{i≤n} x_i| ≤ γ_n(u)·Σ_{i≤n} |x_i|. s 0 is unused.
- `horner4_rounding_bound`: 0 ≤ u, 8u < 1 and |δ_i| ≤ u give |horner4Rounded − poly4| ≤ γ₈(u)·Σ |t_j||d|^j.
- `two_level_block_sum_error_bound`: the bound is (γ_out(1 + γ_in) + γ_in)·Σ M_blk.
  - **It does not assume 0 ≤ γ_in.** If γ_in < 0, the per-block hypothesis forces M_blk = E_blk = S_blk = 0 on B, and the statement degenerates to 0 ≤ 0.
  - So it is still true and not contradictory. γ_in and γ_out are free reals, not highamGamma values.
- `lem_eone_budget_le_eps`: from b_table ≤ 1076·10⁻¹⁸, S_horner ≤ 4.4485 and b_tail ≤ 3·10⁻²³, the budget is ≤ 1794·10⁻¹⁷ and ≤ e1Eps.
  - Only upper bounds are needed, because the budget is monotone.
  - Exact rational evaluation in this seat gives ≈ 1.793199·10⁻¹⁴ at the bounds, so the first conjunct is tight, with a margin of about 8·10⁻¹⁸.
- `lem_eone_tail_arg_bound`: 0 < x_ex, x_hat = x_ex∏_{i<5}(1 + δx_i), |δx_i| ≤ 2⁻⁵³ and 48 ≤ x_hat give 48(1 − 6·2⁻⁵³) ≤ x_ex ∧ 47.99 < x_ex.
- `lem_eone_propagation_under_48`: **the statement takes 19 explicit real-scalar hypotheses over abstract real variables.**
  - It never invokes Real.log, Real.exp, an exponential integral or Euler's constant. The variables named `log_*`, `gamma_*`, `E1_*` and `Ein_*` are unconstrained reals apart from those hypotheses.
  - The Taylor remainder, the E1 sensitivity bound |E1_xhat − E1_xex| ≤ |x_hat − x_ex| / min x_ex x_hat, and the log and constant approximations all enter as assumptions.
  - **Despite the name, the statement has no hypothesis x < 48.**
  - The divisor `min x_ex x_hat` is strictly positive under hypotheses (1)–(3), because each factor 1 + δx_i ≥ 1 − 2⁻⁵³ > 0. So x/0 = 0 cannot fire.
  - x_g appears only in hypotheses (5) and (12). b_tail is pure slack.
  - The result is |horner4Rounded t dx_hat δh − L_hat − E1_xex| ≤ e1SevenPartBudget b_table S_horner b_tail.
- `lem_round_propagation` and `lem_round_of_e1_bound`: abstract I : Finset ℕ, β, functions χ, w, E, v, θ (or δ : ℕ → ℕ → ℝ), t, and reals S, d, l1.
  - The guards 0 ≤ u, 1023u < 1 and (β+1)u < 1 make every γ denominator (indices 3, β+1, 1023) positive.
  - The errors on d and l1 are relative to the computed |d| and |l1|, and the bound contains |l1| itself.
  - The `_of_e1_bound` form replaces the per-term θ with ∏_{i<3}(1 + δ_{k,i}), and replaces A* with E_max·W* under 0 ≤ E ≤ E_max.

## 4. Footgun review (14)

| # | Declaration | Kind | Blind review |
|---|---|---|---|
| 1 | `InT9aClass` | modulo (ℕ) | Moduli 8 and 16 are nonzero constants, so this is a standard residue test. Benign. |
| 2 | `rootNumberSign` | modulo (ℕ) | Modulus 8 is a nonzero constant. Benign. Note that it is only a residue rule. |
| 3 | `IsCongruent` | division (ℚ) | a·b/2 divides by the literal 2. Benign. |
| 4 | `e1Eps` | division (ℝ) | 4/10^14 with Nat-cast literals. Benign. |
| 5 | `e1HalfStep` | division (ℝ) | 1/256 + 1/2^47. Benign. |
| 6 | `unitRoundoff` | division (ℝ) | 1/2^53. Benign. |
| 7 | `e1SevenPartBudget` | division (ℝ) | Constant divisors (600, 2^48, 100, 2^61). The γ₅ and γ₈ subterms at u = 2⁻⁵³ have positive denominators. Benign. |
| 8 | `highamGamma` | division (ℝ) | **Real hazard in the definition:** 1 − j·u can be 0, and then the value is 1/0 = 0. There is no built-in guard. Every theorem that uses it with a variable u assumes j·u < 1 (or 8u < 1, 1023u < 1, (β+1)u < 1). Guarded where it is used. |
| 9 | `roundBound` | division (ℝ) | 1/10^16 is benign. It inherits the highamGamma and roundRho hazard at u = 1/3, 1/(β+1) or 1/1023. Both theorems that use it exclude these through 1023u < 1 and (β+1)u < 1. |
| 10 | `lem_eone_budget_le_eps` | division (ℝ) | Only constant denominators (10^18, 10^4, 10^23, 10^17). Benign. |
| 11 | `lem_eone_propagation_under_48` | division (ℝ) | Constant denominators plus `/ min x_ex x_hat`. The min is > 0 under hypotheses (1)–(3), so the hypothesis cannot be weakened by x/0 = 0. Benign. |
| 12 | `lem_eone_tail_arg_bound` | division (ℝ) | 4799/100. Benign. |
| 13 | `lem_round_propagation` | division (ℝ) | 1/10^16 is a constant. γ denominators are guarded. Benign. |
| 14 | `lem_round_of_e1_bound` | division (ℝ) | Same as #13. Benign. |

No natural-number subtraction or ℕ/ℤ division appears in any statement. The only truncating operations are the two ℕ `%` uses, both with nonzero constant moduli.

## 5. Notable observations
1. `rootNumberSign`, `RootNumberVanishing`, `GZKHypothesis` and `AnalyticSlopeCert` mention no actual L-function. The two `t9a_*` interface theorems are therefore conditional reductions, and their arithmetic content lives in the `GZKHypothesis` assumption.
2. The unconditional arithmetic claims about specific integers come from concrete list membership: `small_set_certified` (1406 numbers) and `t9a_record_witnesses_certified` (8 numbers, all in smallList).
3. The analytic and rounding lemmas are statements about abstract reals and functions. `lem_eone_propagation_under_48` in particular imports all analytic facts as 19 hypotheses and has no `x < 48` hypothesis.
4. Hypotheses that are needed and present: `1 ≤ n` in the two equivalences (the right-hand predicates are true at n = 0) and in `two_torsion_classification`. Absent but harmless: `0 ≤ γ_in` in `two_level_block_sum_error_bound`.
5. The first conjunct of `lem_eone_budget_le_eps` is tight, with a margin of about 8·10⁻¹⁸ on a bound of about 1.794·10⁻¹⁴.
