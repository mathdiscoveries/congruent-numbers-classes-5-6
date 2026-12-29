/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
Generated and checked by AI systems.
-/
module

public import Mathlib.Algebra.Squarefree.Basic
public import Mathlib.Data.Rat.Defs
public import Mathlib.Data.Rat.Lemmas

import Mathlib.NumberTheory.FLT.Four
import Mathlib.NumberTheory.PythagoreanTriples
import Mathlib.Tactic

/-!
# Congruent Numbers: Core Theory, Elliptic Curve Existence Equivalence, and Fermat's Descent

Faithful, 100% unconditional Lean 4 formalization of classical congruent-number theory over `ℚ`:

1. Core definitions:
   - `IsCongruent n`: existence of a rational right triangle `(a, b, c)` of area `n`.
   - `OnCurve n x y`: affine Weierstrass equation `y^2 = x^3 - n^2 x` for `E_n`.
   - `HasNonTwoTorsionPoint n`: existence of a rational point `(x, y)` on `E_n` with `y ≠ 0`.
   - `IsThreeSquaresAP n`: existence of rational `r, s, t > 0` with `s^2 - r^2 = t^2 - s^2 = n`.
   - `InT9aClass n`: squarefree `20,000,000 < n < 25,000,000` with `n ≡ 5 (mod 8)` or `n ≡ 6 (mod 16)`.
2. Unconditional equivalences and structural theorems:
   - `congruent_iff_three_squares_ap`: `1 ≤ n → (IsCongruent n ↔ IsThreeSquaresAP n)`.
   - `congruent_iff_elliptic_point`: `1 ≤ n → (IsCongruent n ↔ HasNonTwoTorsionPoint n)`,
     including BOTH the standard doubling point `((c/2)^2, c(a^2 - b^2)/8)` and the
     `verify.out` point `(n(a+c)/b, 2n^2(a+c)/b^2)`.
   - `two_torsion_classification`: on `E_n`, `y = 0 ↔ x = 0 ∨ x = n ∨ x = -n`.
   - `isCongruent_mul_sq_iff`: square-scaling invariance `IsCongruent (n * k^2) ↔ IsCongruent n`
     for `1 ≤ k`, justifying reduction to squarefree `n`.
   - `not_isCongruent_zero`, `not_isCongruent_one` (Fermat's 1640 infinite descent), and
     `not_isCongruent_two` (via `not_fermat_42`).
-/

@[expose] public section

namespace CongruentNumbers

/-! ### Core Definitions -/

/-- A natural number `n` is **congruent** if it is the area of a right triangle with
positive rational sides `(a, b, c)`. -/
def IsCongruent (n : ℕ) : Prop :=
  ∃ a b c : ℚ, 0 < a ∧ 0 < b ∧ 0 < c ∧ a ^ 2 + b ^ 2 = c ^ 2 ∧ a * b / 2 = (n : ℚ)

/-- Affine equation of the congruent-number elliptic curve `E_n : y^2 = x^3 - n^2 x` over `ℚ`. -/
def OnCurve (n : ℕ) (x y : ℚ) : Prop :=
  y ^ 2 = x ^ 3 - (n : ℚ) ^ 2 * x

/-- `E_n` has a rational point not of order dividing `2` (i.e. with `y ≠ 0`). -/
def HasNonTwoTorsionPoint (n : ℕ) : Prop :=
  ∃ x y : ℚ, OnCurve n x y ∧ y ≠ 0

/-- `n` is the common difference of three positive rational squares in arithmetic progression:
`r^2, s^2, t^2` with `s^2 - r^2 = t^2 - s^2 = n`. -/
def IsThreeSquaresAP (n : ℕ) : Prop :=
  ∃ r s t : ℚ, 0 < r ∧ 0 < s ∧ 0 < t ∧ s ^ 2 - r ^ 2 = (n : ℚ) ∧ t ^ 2 - s ^ 2 = (n : ℚ)

/-- Target class `T` (also denoted `T9a`): squarefree `n` strictly between
`20,000,000` and `25,000,000` satisfying `n ≡ 5 (mod 8)` or `n ≡ 6 (mod 16)`. -/
def InT9aClass (n : ℕ) : Prop :=
  20000000 < n ∧ n < 25000000 ∧ Squarefree n ∧ (n % 8 = 5 ∨ n % 16 = 6)

/-- Standard doubling-formula map from a rational right triangle `(a, b, c)` to a point on `E_n`:
`(x, y) = ((c / 2)^2, c * (a^2 - b^2) / 8)`. -/
def triangleToDoublingPoint (a b c : ℚ) : ℚ × ℚ :=
  ((c / 2) ^ 2, c * (a ^ 2 - b ^ 2) / 8)

/-- Direct rational map matching `verify.py` / `verify.out` from a triangle `(a, b, c)` of area `n`
to a point on `E_n`: `(x, y) = (n * (a + c) / b, 2 * n^2 * (a + c) / b^2)`. -/
def triangleToCurvePoint (n : ℕ) (a b c : ℚ) : ℚ × ℚ :=
  ((n : ℚ) * (a + c) / b, 2 * (n : ℚ) ^ 2 * (a + c) / b ^ 2)

/-- Converse rational map from any non-2-torsion point `(x, y)` on `E_n` (`y ≠ 0`) to a positive
rational right triangle `(a, b, c)` of area `n` (identifying opposite points `(x, y)` and `(x, -y)`
to the same triangle). -/
def curvePointToTriangle (n : ℕ) (x y : ℚ) : ℚ × ℚ × ℚ :=
  (|x ^ 2 - (n : ℚ) ^ 2| / |y|, |2 * (n : ℚ) * x| / |y|, (x ^ 2 + (n : ℚ) ^ 2) / |y|)

/-! ### Basic Non-Congruence and Irrationality of √2 -/

/-- `0` is not a congruent number: positive legs always produce positive area. -/
theorem not_isCongruent_zero : ¬ IsCongruent 0 := by
  rintro ⟨a, b, _, ha, hb, _, _, harea⟩
  have hpos : (0 : ℚ) < a * b / 2 := by positivity
  rw [harea] at hpos
  simp at hpos

/-- No rational number has square `2` (elementary descent on reduced fractions). -/
theorem rat_sq_ne_two (q : ℚ) : q ^ 2 ≠ 2 := by
  intro hq
  have hnum : (q.num : ℚ) ^ 2 = 2 * (q.den : ℚ) ^ 2 := by
    have hden : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
    have hdef : q = (q.num : ℚ) / (q.den : ℚ) := (Rat.num_div_den q).symm
    rw [hdef, div_pow] at hq
    exact (div_eq_iff (pow_ne_zero 2 hden)).mp hq
  have hz : q.num ^ 2 = 2 * (q.den : ℤ) ^ 2 := by exact_mod_cast hnum
  have hnat : q.num.natAbs ^ 2 = 2 * q.den ^ 2 := by
    have h1 : ((q.num.natAbs ^ 2 : ℕ) : ℤ) = ((2 * q.den ^ 2 : ℕ) : ℤ) := by
      push_cast
      rw [sq_abs]
      exact hz
    exact_mod_cast h1
  have h2_num : 2 ∣ q.num.natAbs := by
    apply Nat.Prime.dvd_of_dvd_pow Nat.prime_two
    exact ⟨q.den ^ 2, hnat⟩
  obtain ⟨k, hk⟩ := h2_num
  have h2_den_sq : 2 ∣ q.den ^ 2 := by
    refine ⟨k ^ 2, ?_⟩
    rw [hk] at hnat
    linarith
  have h2_den : 2 ∣ q.den := Nat.Prime.dvd_of_dvd_pow Nat.prime_two h2_den_sq
  have hcop : Nat.Coprime q.num.natAbs q.den := q.reduced
  have hdvd1 : 2 ∣ 1 := by
    rw [← hcop]
    exact Nat.dvd_gcd ⟨k, hk⟩ h2_den
  norm_num at hdvd1

/-- No rational right triangle is isosceles (`a ≠ b` whenever `0 < a, 0 < b, a^2 + b^2 = c^2`). -/
theorem rat_pythagorean_legs_ne {a b c : ℚ} (ha : 0 < a) (_hb : 0 < b)
    (hpyth : a ^ 2 + b ^ 2 = c ^ 2) : a ≠ b := by
  intro hab
  subst hab
  have ha0 : a ≠ 0 := ne_of_gt ha
  apply rat_sq_ne_two (c / a)
  rw [div_pow, div_eq_iff (pow_ne_zero 2 ha0)]
  linarith

/-! ### Three Squares in Arithmetic Progression -/

/-- A positive integer `n ≥ 1` is congruent if and only if `n` is the common difference of three
positive rational squares in arithmetic progression. -/
theorem congruent_iff_three_squares_ap {n : ℕ} (hn : 1 ≤ n) :
    IsCongruent n ↔ IsThreeSquaresAP n := by
  constructor
  · rintro ⟨a, b, c, ha, hb, hc, hpyth, harea⟩
    have hne : a ≠ b := rat_pythagorean_legs_ne ha hb hpyth
    refine ⟨|a - b| / 2, c / 2, (a + b) / 2, ?_, ?_, ?_, ?_, ?_⟩
    · have hsub : a - b ≠ 0 := sub_ne_zero.mpr hne
      have habs : 0 < |a - b| := abs_pos.mpr hsub
      positivity
    · positivity
    · positivity
    · have hsq : |a - b| ^ 2 = (a - b) ^ 2 := sq_abs (a - b)
      calc
        (c / 2) ^ 2 - (|a - b| / 2) ^ 2
            = (c ^ 2 - |a - b| ^ 2) / 4 := by ring
        _ = (c ^ 2 - (a - b) ^ 2) / 4 := by rw [hsq]
        _ = ((a ^ 2 + b ^ 2) - (a - b) ^ 2) / 4 := by rw [← hpyth]
        _ = a * b / 2 := by ring
        _ = (n : ℚ) := harea
    · calc
        ((a + b) / 2) ^ 2 - (c / 2) ^ 2
            = ((a + b) ^ 2 - c ^ 2) / 4 := by ring
        _ = ((a + b) ^ 2 - (a ^ 2 + b ^ 2)) / 4 := by rw [← hpyth]
        _ = a * b / 2 := by ring
        _ = (n : ℚ) := harea
  · rintro ⟨r, s, t, hr, hs, ht, hsr, hts⟩
    have hn_pos : (0 : ℚ) < (n : ℚ) := by exact_mod_cast (by omega : 0 < n)
    have hrt_sq : r ^ 2 < t ^ 2 := by linarith
    have hrt : r < t := by nlinarith
    refine ⟨t - r, t + r, 2 * s, by linarith, by linarith, by linarith, ?_, ?_⟩
    · have hsum : t ^ 2 + r ^ 2 = 2 * s ^ 2 := by linarith
      calc
        (t - r) ^ 2 + (t + r) ^ 2 = 2 * (t ^ 2 + r ^ 2) := by ring
        _ = 2 * (2 * s ^ 2) := by rw [hsum]
        _ = (2 * s) ^ 2 := by ring
    · calc
        (t - r) * (t + r) / 2 = ((t ^ 2 - s ^ 2) + (s ^ 2 - r ^ 2)) / 2 := by ring
        _ = ((n : ℚ) + (n : ℚ)) / 2 := by rw [hts, hsr]
        _ = (n : ℚ) := by ring

/-! ### Equivalence of Existence with Elliptic Curve `E_n : y^2 = x^3 - n^2 x` -/

/-- The standard doubling point `((c/2)^2, c(a^2 - b^2)/8)` from a rational right triangle
of area `n` lies on `E_n` and has `y ≠ 0`. -/
theorem triangleToDoublingPoint_onCurve {n : ℕ} {a b c : ℚ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hpyth : a ^ 2 + b ^ 2 = c ^ 2) (harea : a * b / 2 = (n : ℚ)) :
    OnCurve n (triangleToDoublingPoint a b c).1 (triangleToDoublingPoint a b c).2 ∧
      (triangleToDoublingPoint a b c).2 ≠ 0 := by
  simp only [triangleToDoublingPoint, OnCurve]
  constructor
  · rw [← harea]
    linear_combination (c ^ 2 * (a ^ 2 + b ^ 2 + c ^ 2) / 64) * hpyth
  · have hne : a ≠ b := rat_pythagorean_legs_ne ha hb hpyth
    have hsub : a - b ≠ 0 := sub_ne_zero.mpr hne
    have hadd : a + b ≠ 0 := ne_of_gt (add_pos ha hb)
    have hdiff : a ^ 2 - b ^ 2 ≠ 0 := by
      have : a ^ 2 - b ^ 2 = (a - b) * (a + b) := by ring
      rw [this]
      exact mul_ne_zero hsub hadd
    have hc0 : c ≠ 0 := ne_of_gt hc
    exact div_ne_zero (mul_ne_zero hc0 hdiff) (by norm_num)

/-- The `verify.out` point `(n(a+c)/b, 2n^2(a+c)/b^2)` from a rational right triangle
of area `n ≥ 1` lies on `E_n` and has `y ≠ 0`. -/
theorem triangleToCurvePoint_onCurve {n : ℕ} (hn : 1 ≤ n) {a b c : ℚ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hpyth : a ^ 2 + b ^ 2 = c ^ 2) (harea : a * b / 2 = (n : ℚ)) :
    OnCurve n (triangleToCurvePoint n a b c).1 (triangleToCurvePoint n a b c).2 ∧
      (triangleToCurvePoint n a b c).2 ≠ 0 := by
  simp only [triangleToCurvePoint, OnCurve]
  have hb0 : b ≠ 0 := ne_of_gt hb
  have hn_pos : (0 : ℚ) < (n : ℚ) := by exact_mod_cast (by omega : 0 < n)
  have h2n : 2 * (n : ℚ) = a * b := by linarith
  constructor
  · field_simp [hb0]
    linear_combination 2 * (a + c) * h2n + b * hpyth
  · have hnum : 0 < 2 * (n : ℚ) ^ 2 * (a + c) := by positivity
    exact div_ne_zero (ne_of_gt hnum) (pow_ne_zero 2 hb0)

/-- Every non-2-torsion point `(x, y)` on `E_n` (`y ≠ 0`, `n ≥ 1`) yields a positive rational
right triangle of area `n` via `curvePointToTriangle`. -/
theorem curvePointToTriangle_valid {n : ℕ} (hn : 1 ≤ n) {x y : ℚ}
    (hcur : OnCurve n x y) (hy : y ≠ 0) :
    let t := curvePointToTriangle n x y
    0 < t.1 ∧ 0 < t.2.1 ∧ 0 < t.2.2 ∧
      t.1 ^ 2 + t.2.1 ^ 2 = t.2.2 ^ 2 ∧ t.1 * t.2.1 / 2 = (n : ℚ) := by
  dsimp only [curvePointToTriangle]
  have hn_pos : (0 : ℚ) < (n : ℚ) := by exact_mod_cast (by omega : 0 < n)
  have hy_abs_pos : 0 < |y| := abs_pos.mpr hy
  have hfact : y ^ 2 = x * (x ^ 2 - (n : ℚ) ^ 2) := by
    rw [hcur]; ring
  have hy2_ne : y ^ 2 ≠ 0 := pow_ne_zero 2 hy
  have hx_ne : x ≠ 0 := by
    intro hx0
    rw [hx0, zero_mul] at hfact
    exact hy2_ne hfact
  have hx2_ne : x ^ 2 - (n : ℚ) ^ 2 ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hfact
    exact hy2_ne hfact
  have ha_pos : 0 < |x ^ 2 - (n : ℚ) ^ 2| / |y| :=
    div_pos (abs_pos.mpr hx2_ne) hy_abs_pos
  have hb_pos : 0 < |2 * (n : ℚ) * x| / |y| := by
    have hne : 2 * (n : ℚ) * x ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero (ne_of_gt hn_pos)) hx_ne
    exact div_pos (abs_pos.mpr hne) hy_abs_pos
  have hc_pos : 0 < (x ^ 2 + (n : ℚ) ^ 2) / |y| := by
    have hnum : 0 < x ^ 2 + (n : ℚ) ^ 2 := by positivity
    exact div_pos hnum hy_abs_pos
  refine ⟨ha_pos, hb_pos, hc_pos, ?_, ?_⟩
  · have hy_abs_ne : |y| ≠ 0 := ne_of_gt hy_abs_pos
    rw [div_pow, div_pow, div_pow, ← add_div, sq_abs, sq_abs]
    congr 1
    ring
  · have hy_abs_ne : |y| ≠ 0 := ne_of_gt hy_abs_pos
    have hmul_abs : |x ^ 2 - (n : ℚ) ^ 2| * |2 * (n : ℚ) * x| = 2 * (n : ℚ) * y ^ 2 := by
      rw [← abs_mul]
      have hrew : (x ^ 2 - (n : ℚ) ^ 2) * (2 * (n : ℚ) * x) = 2 * (n : ℚ) * y ^ 2 := by
        rw [hfact]; ring
      rw [hrew, abs_of_nonneg (by positivity)]
    calc
      |x ^ 2 - (n : ℚ) ^ 2| / |y| * (|2 * (n : ℚ) * x| / |y|) / 2
          = (|x ^ 2 - (n : ℚ) ^ 2| * |2 * (n : ℚ) * x|) / (2 * |y| ^ 2) := by ring
      _ = (2 * (n : ℚ) * y ^ 2) / (2 * y ^ 2) := by rw [hmul_abs, sq_abs]
      _ = (n : ℚ) := by
            have h2y : 2 * y ^ 2 ≠ 0 := mul_ne_zero two_ne_zero hy2_ne
            field_simp [h2y]

/-- **Fundamental Elliptic-Curve Equivalence**: for `n ≥ 1`, `n` is congruent if and only if
`E_n : y^2 = x^3 - n^2 x` has a rational point `(x, y)` with `y ≠ 0`. -/
theorem congruent_iff_elliptic_point {n : ℕ} (hn : 1 ≤ n) :
    IsCongruent n ↔ HasNonTwoTorsionPoint n := by
  constructor
  · rintro ⟨a, b, c, ha, hb, hc, hpyth, harea⟩
    exact ⟨_, _, triangleToCurvePoint_onCurve hn ha hb hc hpyth harea⟩
  · rintro ⟨x, y, hcur, hy⟩
    have hv := curvePointToTriangle_valid hn hcur hy
    exact ⟨_, _, _, hv.1, hv.2.1, hv.2.2.1, hv.2.2.2.1, hv.2.2.2.2⟩

/-- **2-Torsion Classification on `E_n`**: an affine rational point `(x, y)` on
`y^2 = x^3 - n^2 x` has `y = 0` if and only if `x ∈ {0, n, -n}`. -/
theorem two_torsion_classification {n : ℕ} (_hn : 1 ≤ n) (x y : ℚ) (h : OnCurve n x y) :
    y = 0 ↔ x = 0 ∨ x = (n : ℚ) ∨ x = -(n : ℚ) := by
  have hfact : y ^ 2 = x * (x - (n : ℚ)) * (x + (n : ℚ)) := by
    rw [h]; ring
  constructor
  · intro hy
    rw [hy, zero_pow two_ne_zero] at hfact
    rcases mul_eq_zero.mp hfact.symm with h1 | h3
    · rcases mul_eq_zero.mp h1 with h0 | h2
      · exact Or.inl h0
      · exact Or.inr (Or.inl (sub_eq_zero.mp h2))
    · exact Or.inr (Or.inr (eq_neg_of_add_eq_zero_left h3))
  · intro hx
    have hy2 : y ^ 2 = 0 := by
      rw [hfact]
      rcases hx with rfl | rfl | rfl <;> ring
    exact sq_eq_zero_iff.mp hy2

/-! ### Square-Scaling Invariance (Reduction to Squarefree `n`) -/

/-- Multiplying `n` by any positive square `k^2` preserves congruence (`IsCongruent (n * k^2) ↔ IsCongruent n`).
This justifies restricting congruent-number classification to squarefree integers. -/
theorem isCongruent_mul_sq_iff (n : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    IsCongruent (n * k ^ 2) ↔ IsCongruent n := by
  have hk_pos : (0 : ℚ) < (k : ℚ) := by exact_mod_cast (by omega : 0 < k)
  have hk0 : (k : ℚ) ≠ 0 := ne_of_gt hk_pos
  constructor
  · rintro ⟨a, b, c, ha, hb, hc, hpyth, harea⟩
    refine ⟨a / k, b / k, c / k, div_pos ha hk_pos, div_pos hb hk_pos, div_pos hc hk_pos, ?_, ?_⟩
    · rw [div_pow, div_pow, div_pow, ← add_div, hpyth]
    · have harea' : a * b / 2 = (n : ℚ) * (k : ℚ) ^ 2 := by
        simpa [Nat.cast_mul, Nat.cast_pow] using harea
      calc
        a / (k : ℚ) * (b / (k : ℚ)) / 2 = (a * b / 2) / (k : ℚ) ^ 2 := by ring
        _ = ((n : ℚ) * (k : ℚ) ^ 2) / (k : ℚ) ^ 2 := by rw [harea']
        _ = (n : ℚ) := mul_div_cancel_right₀ (n : ℚ) (pow_ne_zero 2 hk0)
  · rintro ⟨a, b, c, ha, hb, hc, hpyth, harea⟩
    refine ⟨k * a, k * b, k * c, mul_pos hk_pos ha, mul_pos hk_pos hb, mul_pos hk_pos hc, ?_, ?_⟩
    · calc
        ((k : ℚ) * a) ^ 2 + ((k : ℚ) * b) ^ 2 = (k : ℚ) ^ 2 * (a ^ 2 + b ^ 2) := by ring
        _ = (k : ℚ) ^ 2 * c ^ 2 := by rw [hpyth]
        _ = ((k : ℚ) * c) ^ 2 := by ring
    · push_cast
      calc
        (k : ℚ) * a * ((k : ℚ) * b) / 2 = (a * b / 2) * (k : ℚ) ^ 2 := by ring
        _ = (n : ℚ) * (k : ℚ) ^ 2 := by rw [harea]

/-! ### Fermat's Infinite Descent: `1` and `2` Are Not Congruent -/

/-- Helper: clear denominators of a rational right triangle of area `n` to obtain positive integers
`(U, V, W, D)` with `U^2 + V^2 = W^2` and `U * V = 2 * n * D^2`. -/
private lemma exists_int_triangle_of_isCongruent {n : ℕ} (h : IsCongruent n) :
    ∃ U V W D : ℤ, 0 < U ∧ 0 < V ∧ 0 < W ∧ 0 < D ∧
      U ^ 2 + V ^ 2 = W ^ 2 ∧ U * V = 2 * (n : ℤ) * D ^ 2 := by
  rcases h with ⟨a, b, c, ha, hb, hc, hpyth, harea⟩
  let d : ℕ := a.den * b.den * c.den
  have hd_pos : 0 < d := Nat.mul_pos (Nat.mul_pos a.den_pos b.den_pos) c.den_pos
  have hd_qpos : (0 : ℚ) < (d : ℚ) := Nat.cast_pos.mpr hd_pos
  let U : ℤ := a.num * (b.den * c.den : ℕ)
  let V : ℤ := b.num * (a.den * c.den : ℕ)
  let W : ℤ := c.num * (a.den * b.den : ℕ)
  have hU_eq : (U : ℚ) = (d : ℚ) * a := by
    have hda : (a.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr a.den_nz
    have ha_mul : (a.den : ℚ) * a = (a.num : ℚ) := by
      rw [mul_comm]; exact ((div_eq_iff hda).mp (Rat.num_div_den a)).symm
    calc
      (U : ℚ) = (a.num : ℚ) * (b.den : ℚ) * (c.den : ℚ) := by simp only [U]; push_cast; ring
      _ = ((a.den : ℚ) * a) * (b.den : ℚ) * (c.den : ℚ) := by rw [ha_mul]
      _ = (d : ℚ) * a := by simp only [d]; push_cast; ring
  have hV_eq : (V : ℚ) = (d : ℚ) * b := by
    have hdb : (b.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr b.den_nz
    have hb_mul : (b.den : ℚ) * b = (b.num : ℚ) := by
      rw [mul_comm]; exact ((div_eq_iff hdb).mp (Rat.num_div_den b)).symm
    calc
      (V : ℚ) = (b.num : ℚ) * (a.den : ℚ) * (c.den : ℚ) := by simp only [V]; push_cast; ring
      _ = ((b.den : ℚ) * b) * (a.den : ℚ) * (c.den : ℚ) := by rw [hb_mul]
      _ = (d : ℚ) * b := by simp only [d]; push_cast; ring
  have hW_eq : (W : ℚ) = (d : ℚ) * c := by
    have hdc : (c.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr c.den_nz
    have hc_mul : (c.den : ℚ) * c = (c.num : ℚ) := by
      rw [mul_comm]; exact ((div_eq_iff hdc).mp (Rat.num_div_den c)).symm
    calc
      (W : ℚ) = (c.num : ℚ) * (a.den : ℚ) * (b.den : ℚ) := by simp only [W]; push_cast; ring
      _ = ((c.den : ℚ) * c) * (a.den : ℚ) * (b.den : ℚ) := by rw [hc_mul]
      _ = (d : ℚ) * c := by simp only [d]; push_cast; ring
  have hU_pos : 0 < U := by
    have : (0 : ℚ) < (U : ℚ) := by rw [hU_eq]; exact mul_pos hd_qpos ha
    exact_mod_cast this
  have hV_pos : 0 < V := by
    have : (0 : ℚ) < (V : ℚ) := by rw [hV_eq]; exact mul_pos hd_qpos hb
    exact_mod_cast this
  have hW_pos : 0 < W := by
    have : (0 : ℚ) < (W : ℚ) := by rw [hW_eq]; exact mul_pos hd_qpos hc
    exact_mod_cast this
  have hpyth_q : ((U ^ 2 + V ^ 2 : ℤ) : ℚ) = ((W ^ 2 : ℤ) : ℚ) := by
    push_cast
    rw [hU_eq, hV_eq, hW_eq]
    calc
      ((d : ℚ) * a) ^ 2 + ((d : ℚ) * b) ^ 2 = (d : ℚ) ^ 2 * (a ^ 2 + b ^ 2) := by ring
      _ = (d : ℚ) ^ 2 * c ^ 2 := by rw [hpyth]
      _ = ((d : ℚ) * c) ^ 2 := by ring
  have harea_q : ((U * V : ℤ) : ℚ) = ((2 * (n : ℤ) * (d : ℤ) ^ 2 : ℤ) : ℚ) := by
    push_cast
    rw [hU_eq, hV_eq]
    have hab : a * b = 2 * (n : ℚ) := by linarith
    calc
      (d : ℚ) * a * ((d : ℚ) * b) = (a * b) * (d : ℚ) ^ 2 := by ring
      _ = 2 * (n : ℚ) * (d : ℚ) ^ 2 := by rw [hab]
  refine ⟨U, V, W, (d : ℤ), hU_pos, hV_pos, hW_pos, Int.natCast_pos.mpr hd_pos, ?_, ?_⟩
  · exact_mod_cast hpyth_q
  · exact_mod_cast harea_q

/-- Helper: if `p` is prime and `p^2 ∣ 2 * D^2` over `ℤ`, then `p ∣ D`. -/
private lemma prime_dvd_of_sq_dvd_two_mul_sq {p : ℕ} (hp : p.Prime) {D : ℤ}
    (hdvd : (p : ℤ) ^ 2 ∣ 2 * D ^ 2) : (p : ℤ) ∣ D := by
  by_cases hp2 : p = 2
  · subst hp2
    have h2D2 : (2 : ℤ) ∣ D ^ 2 := by
      rcases hdvd with ⟨k, hk⟩
      push_cast at hk
      exact ⟨k, by linarith⟩
    exact Int.Prime.dvd_pow' Nat.prime_two h2D2
  · have hcop : IsCoprime ((p : ℤ) ^ 2) 2 := by
      apply IsCoprime.pow_left
      rw [Int.isCoprime_iff_gcd_eq_one]
      have hgcd : Nat.Coprime p 2 := (Nat.Prime.coprime_iff_not_dvd hp).mpr (by
        intro h
        have hle := Nat.le_of_dvd (by decide) h
        have h2le := hp.two_le
        omega)
      change Int.gcd (p : ℤ) (2 : ℕ) = 1
      rw [Int.gcd_natCast_natCast]
      exact hgcd
    have hp2D2 : (p : ℤ) ^ 2 ∣ D ^ 2 := hcop.dvd_of_dvd_mul_left hdvd
    exact (Int.pow_dvd_pow_iff two_ne_zero).mp hp2D2

/-- Helper: if `0 < a` and `0 < b` with `Int.gcd a b = 1` and `a * b = c^2`, then both `a` and `b`
are squares of positive integers. -/
private lemma pos_sq_both_of_gcd_eq_one {a b c : ℤ} (ha : 0 < a) (hb : 0 < b)
    (hcop : Int.gcd a b = 1) (hmul : a * b = c ^ 2) :
    (∃ x : ℤ, 0 < x ∧ a = x ^ 2) ∧ (∃ y : ℤ, 0 < y ∧ b = y ^ 2) := by
  constructor
  · obtain ⟨u, hu⟩ := Int.sq_of_gcd_eq_one hcop hmul
    rcases hu with hpos | hneg
    · have hu0 : u ≠ 0 := by intro h0; subst h0; simp at hpos; omega
      exact ⟨|u|, abs_pos.mpr hu0, by rw [hpos, sq_abs]⟩
    · exfalso; have : -u ^ 2 ≤ 0 := neg_nonpos.mpr (sq_nonneg u); omega
  · have hcop' : Int.gcd b a = 1 := by rwa [Int.gcd_comm]
    have hmul' : b * a = c ^ 2 := by rwa [mul_comm]
    obtain ⟨v, hv⟩ := Int.sq_of_gcd_eq_one hcop' hmul'
    rcases hv with hpos | hneg
    · have hv0 : v ≠ 0 := by intro h0; subst h0; simp at hpos; omega
      exact ⟨|v|, abs_pos.mpr hv0, by rw [hpos, sq_abs]⟩
    · exfalso; have : -v ^ 2 ≤ 0 := neg_nonpos.mpr (sq_nonneg v); omega

/-- **Fermat's Right Triangle Theorem (`1` is not congruent)**:
There is no rational right triangle of area `1`.
Proved unconditionally via Fermat's 1640 infinite descent on positive integer solutions
of `U^2 + V^2 = W^2, U * V = 2 * D^2`. -/
theorem not_isCongruent_one : ¬ IsCongruent 1 := by
  intro h1
  obtain ⟨U0, V0, W0, D0, hU0, hV0, hW0, hD0, hP0, hA0⟩ := exists_int_triangle_of_isCongruent h1
  simp only [Nat.cast_one, mul_one] at hA0
  let Sol : ℕ → Prop := fun w =>
    ∃ U V W D : ℤ, 0 < U ∧ 0 < V ∧ 0 < W ∧ 0 < D ∧
      W.natAbs = w ∧ U ^ 2 + V ^ 2 = W ^ 2 ∧ U * V = 2 * D ^ 2
  have hex : ∃ w, Sol w := ⟨W0.natAbs, U0, V0, W0, D0, hU0, hV0, hW0, hD0, rfl, hP0, hA0⟩
  classical
  let wmin := Nat.find hex
  have hmin_spec : Sol wmin := Nat.find_spec hex
  have hmin_le : ∀ w, Sol w → wmin ≤ w := fun w hw => Nat.find_min' hex hw
  rcases hmin_spec with ⟨U, V, W, D, hU, hV, hW, hD, hWabs, hpyth, harea⟩
  -- Step 1: By minimality of `W`, `Int.gcd U V = 1`.
  have hcop : Int.gcd U V = 1 := by
    by_contra hncop
    obtain ⟨p, hp, hpU, hpV⟩ := Nat.Prime.not_coprime_iff_dvd.mp hncop
    obtain ⟨U1, rfl⟩ := Int.natCast_dvd.mpr hpU
    obtain ⟨V1, rfl⟩ := Int.natCast_dvd.mpr hpV
    have hp_pos : (0 : ℤ) < (p : ℤ) := Int.natCast_pos.mpr hp.pos
    have hp_ne : (p : ℤ) ≠ 0 := ne_of_gt hp_pos
    have hpW : (p : ℤ) ∣ W := by
      rw [← Int.pow_dvd_pow_iff two_ne_zero, ← hpyth]
      exact ⟨U1 ^ 2 + V1 ^ 2, by ring⟩
    obtain ⟨W1, rfl⟩ := hpW
    have hpD : (p : ℤ) ∣ D := by
      apply prime_dvd_of_sq_dvd_two_mul_sq hp
      rw [← harea]
      exact ⟨U1 * V1, by ring⟩
    obtain ⟨D1, rfl⟩ := hpD
    have hU1 : 0 < U1 := pos_of_mul_pos_right hU (le_of_lt hp_pos)
    have hV1 : 0 < V1 := pos_of_mul_pos_right hV (le_of_lt hp_pos)
    have hW1 : 0 < W1 := pos_of_mul_pos_right hW (le_of_lt hp_pos)
    have hD1 : 0 < D1 := pos_of_mul_pos_right hD (le_of_lt hp_pos)
    have hpyth1 : U1 ^ 2 + V1 ^ 2 = W1 ^ 2 := by
      apply (mul_right_inj' (pow_ne_zero 2 hp_ne)).mp
      linear_combination hpyth
    have harea1 : U1 * V1 = 2 * D1 ^ 2 := by
      apply (mul_right_inj' (pow_ne_zero 2 hp_ne)).mp
      linear_combination harea
    have hle := hmin_le W1.natAbs ⟨U1, V1, W1, D1, hU1, hV1, hW1, hD1, rfl, hpyth1, harea1⟩
    rw [← hWabs, Int.natAbs_mul, Int.natAbs_natCast] at hle
    have hW1_pos : 0 < W1.natAbs := Int.natAbs_pos.mpr (ne_of_gt hW1)
    have hgt : W1.natAbs < p * W1.natAbs :=
      lt_mul_of_one_lt_left hW1_pos hp.one_lt
    omega
  -- Step 2: WLOG pick the odd leg `A` and even leg `B`.
  have hodd_pair : ∃ A B : ℤ, 0 < A ∧ 0 < B ∧ A % 2 = 1 ∧ Int.gcd A B = 1 ∧
      PythagoreanTriple A B W ∧ A * B = 2 * D ^ 2 := by
    have hpt : PythagoreanTriple U V W := by
      delta PythagoreanTriple; linear_combination hpyth
    rcases hpt.even_odd_of_coprime hcop with ⟨_, hVodd⟩ | ⟨hUodd, _⟩
    · refine ⟨V, U, hV, hU, hVodd, by rwa [Int.gcd_comm], hpt.symm, by linarith⟩
    · exact ⟨U, V, hU, hV, hUodd, hcop, hpt, harea⟩
  rcases hodd_pair with ⟨A, B, hA, hB, hAodd, hcopAB, hpt, hAB⟩
  -- Step 3: Classify primitive Pythagorean triple `(A, B, W)` via `coprime_classification'`.
  obtain ⟨m, n, hA_eq, hB_eq, hW_eq, hcop_mn, hpar_mn, hm_nonneg⟩ :=
    hpt.coprime_classification' hcopAB hAodd hW
  have hm_pos : 0 < m := by
    rcases lt_or_eq_of_le hm_nonneg with h | rfl
    · exact h
    · simp at hB_eq; omega
  have hn_pos : 0 < n := by
    have : 0 < 2 * m * n := by linarith
    nlinarith
  have hmn_gt : n < m := by
    have : 0 < (m - n) * (m + n) := by nlinarith
    nlinarith
  -- Step 4: `m * n * (m + n) * (m - n) = D^2` with all 4 factors pairwise coprime and positive.
  have hprod_sq : m * n * ((m + n) * (m - n)) = D ^ 2 := by
    have h2 : 2 * (m * n * ((m + n) * (m - n))) = 2 * D ^ 2 := by
      linear_combination (by ring : 2 * (m * n * ((m + n) * (m - n))) = (m ^ 2 - n ^ 2) * (2 * m * n)) -
        hA_eq * (2 * m * n) - A * hB_eq + hAB
    linarith
  have hcop_is : IsCoprime m n := Int.isCoprime_iff_gcd_eq_one.mpr hcop_mn
  have hcop_m_add : IsCoprime m (m + n) := by
    have := hcop_is.add_mul_left_right 1
    simpa [add_comm] using this
  have hcop_m_sub : IsCoprime m (m - n) := by
    have := hcop_is.neg_right.add_mul_left_right 1
    simpa [sub_eq_add_neg, add_comm] using this
  have hcop_n_add : IsCoprime n (m + n) := by
    have := hcop_is.symm.add_mul_left_right 1
    simpa using this
  have hcop_n_sub : IsCoprime n (m - n) := by
    have := hcop_is.symm.add_mul_left_right (-1)
    simpa [sub_eq_add_neg] using this
  have hadd_odd : (m + n) % 2 = 1 := by
    rcases hpar_mn with ⟨hm2, hn2⟩ | ⟨hm2, hn2⟩ <;> omega
  have hcop_add_sub : IsCoprime (m + n) (m - n) := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    by_contra hnc
    obtain ⟨p, hp, hp1, hp2⟩ := Nat.Prime.not_coprime_iff_dvd.mp hnc
    have h1 : (p : ℤ) ∣ m + n := Int.natCast_dvd.mpr hp1
    have h2 : (p : ℤ) ∣ m - n := Int.natCast_dvd.mpr hp2
    have h2m : (p : ℤ) ∣ 2 * m := by
      have : 2 * m = (m + n) + (m - n) := by ring
      rw [this]; exact dvd_add h1 h2
    have h2n : (p : ℤ) ∣ 2 * n := by
      have : 2 * n = (m + n) - (m - n) := by ring
      rw [this]; exact dvd_sub h1 h2
    have hp_ne2 : p ≠ 2 := by
      intro hp2eq
      subst hp2eq
      have : (2 : ℤ) ∣ m + n := h1
      omega
    have hpm : (p : ℤ) ∣ m := (Int.Prime.dvd_mul' hp h2m).resolve_left (by
      intro hdiv2
      have hdiv2' : p ∣ 2 := Int.natCast_dvd_natCast.mp hdiv2
      have hle := Nat.le_of_dvd (by decide) hdiv2'
      have h2le := hp.two_le
      omega)
    have hpn : (p : ℤ) ∣ n := (Int.Prime.dvd_mul' hp h2n).resolve_left (by
      intro hdiv2
      have hdiv2' : p ∣ 2 := Int.natCast_dvd_natCast.mp hdiv2
      have hle := Nat.le_of_dvd (by decide) hdiv2'
      have h2le := hp.two_le
      omega)
    have hdvd1 : p ∣ 1 := by
      rw [← hcop_mn]
      exact Nat.dvd_gcd (Int.natCast_dvd.mp hpm) (Int.natCast_dvd.mp hpn)
    have h2le := hp.two_le
    have hle := Nat.le_of_dvd (by decide) hdvd1
    omega
  -- Split `m * n * ((m + n) * (m - n)) = D^2` into squares of `m, n, m+n, m-n`.
  have hcop_mn_prod : Int.gcd (m * n) ((m + n) * (m - n)) = 1 :=
    Int.isCoprime_iff_gcd_eq_one.mp
      ((hcop_m_add.mul_right hcop_m_sub).mul_left (hcop_n_add.mul_right hcop_n_sub))
  obtain ⟨⟨u1, _, hmn_sq⟩, ⟨u2, _, hpm_sq⟩⟩ :=
    pos_sq_both_of_gcd_eq_one (mul_pos hm_pos hn_pos) (mul_pos (by omega) (by omega))
      hcop_mn_prod hprod_sq
  obtain ⟨⟨x, hx_pos, hm_sq⟩, ⟨y, hy_pos, hn_sq⟩⟩ :=
    pos_sq_both_of_gcd_eq_one hm_pos hn_pos hcop_mn hmn_sq
  obtain ⟨⟨z, hz_pos, hadd_sq⟩, ⟨w, hw_pos, hsub_sq⟩⟩ :=
    pos_sq_both_of_gcd_eq_one (by omega) (by omega)
      (Int.isCoprime_iff_gcd_eq_one.mp hcop_add_sub) hpm_sq
  -- Step 5: Construct strictly smaller solution `(p', q', x, D')` with `x < W`.
  have hz_gt_w : w < z := by nlinarith only [hz_pos, hw_pos, hadd_sq, hsub_sq, hn_pos]
  have hz_odd : z % 2 = 1 := by
    have : z ^ 2 % 2 = 1 := by rw [← hadd_sq]; exact hadd_odd
    rcases Int.emod_two_eq_zero_or_one z with h | h
    · exfalso
      have : z ^ 2 % 2 = 0 := by rw [sq, Int.mul_emod, h]; norm_num
      omega
    · exact h
  have hw_odd : w % 2 = 1 := by
    have hsub_odd : (m - n) % 2 = 1 := by
      rcases hpar_mn with ⟨hm2, hn2⟩ | ⟨hm2, hn2⟩ <;> omega
    have : w ^ 2 % 2 = 1 := by rw [← hsub_sq]; exact hsub_odd
    rcases Int.emod_two_eq_zero_or_one w with h | h
    · exfalso
      have : w ^ 2 % 2 = 0 := by rw [sq, Int.mul_emod, h]; norm_num
      omega
    · exact h
  let p' : ℤ := (z + w) / 2
  let q' : ℤ := (z - w) / 2
  have hp'_eq : 2 * p' = z + w := by dsimp [p']; omega
  have hq'_eq : 2 * q' = z - w := by dsimp [q']; omega
  have hp'_pos : 0 < p' := by omega
  have hq'_pos : 0 < q' := by omega
  have hpyth' : p' ^ 2 + q' ^ 2 = x ^ 2 := by
    have : 4 * (p' ^ 2 + q' ^ 2) = 4 * x ^ 2 := by
      calc
        4 * (p' ^ 2 + q' ^ 2) = (2 * p') ^ 2 + (2 * q') ^ 2 := by ring
        _ = (z + w) ^ 2 + (z - w) ^ 2 := by rw [hp'_eq, hq'_eq]
        _ = 2 * (z ^ 2 + w ^ 2) := by ring
        _ = 2 * ((m + n) + (m - n)) := by rw [← hadd_sq, ← hsub_sq]
        _ = 4 * m := by ring
        _ = 4 * x ^ 2 := by rw [hm_sq]
    linarith
  have h2pq : 2 * p' * q' = y ^ 2 := by
    have : 4 * (2 * p' * q') = 4 * y ^ 2 := by
      calc
        4 * (2 * p' * q') = 2 * ((2 * p') * (2 * q')) := by ring
        _ = 2 * ((z + w) * (z - w)) := by rw [hp'_eq, hq'_eq]
        _ = 2 * (z ^ 2 - w ^ 2) := by ring
        _ = 2 * ((m + n) - (m - n)) := by rw [← hadd_sq, ← hsub_sq]
        _ = 4 * n := by ring
        _ = 4 * y ^ 2 := by rw [hn_sq]
    linarith
  have hy_even : (2 : ℤ) ∣ y := by
    have hy2 : (2 : ℤ) ∣ y ^ 2 := ⟨p' * q', by linarith only [h2pq]⟩
    exact Int.Prime.dvd_pow' Nat.prime_two hy2
  obtain ⟨D', hD'_eq⟩ := hy_even
  have hD'_pos : 0 < D' := by omega
  have harea' : p' * q' = 2 * D' ^ 2 := by
    have : 2 * (p' * q') = 2 * (2 * D' ^ 2) := by
      calc
        2 * (p' * q') = y ^ 2 := by linarith only [h2pq]
        _ = (2 * D') ^ 2 := by rw [hD'_eq]
        _ = 2 * (2 * D' ^ 2) := by ring
    linarith only [this]
  -- Step 6: `x < W` contradicts minimality of `wmin = W.natAbs`.
  have hle := hmin_le x.natAbs ⟨p', q', x, D', hp'_pos, hq'_pos, hx_pos, hD'_pos, rfl, hpyth', harea'⟩
  have hx_lt_W : x < W := by
    have hx_le_m : x ≤ m := by nlinarith only [hx_pos, hm_sq]
    have hm_le_m2 : m ≤ m ^ 2 := by nlinarith only [hm_pos]
    have hn2_pos : 0 < n ^ 2 := sq_pos_of_pos hn_pos
    linarith only [hx_le_m, hm_le_m2, hn2_pos, hW_eq]
  have hx_lt_Wabs : x.natAbs < W.natAbs := by
    have hx_cast : (x.natAbs : ℤ) = x := Int.natAbs_of_nonneg (le_of_lt hx_pos)
    have hW_cast : (W.natAbs : ℤ) = W := Int.natAbs_of_nonneg (le_of_lt hW)
    omega
  omega

/-- **`2` is not a congruent number**: proved unconditionally by reducing a primitive integer
right triangle of area `2 * D^2` to `x^4 + y^4 = W^2` and applying Mathlib's `not_fermat_42`. -/
theorem not_isCongruent_two : ¬ IsCongruent 2 := by
  intro h2
  obtain ⟨U0, V0, W0, D0, hU0, hV0, hW0, hD0, hP0, hA0⟩ := exists_int_triangle_of_isCongruent h2
  -- Here `U0 * V0 = 4 * D0^2 = (2 * D0)^2`.
  have hA0' : U0 * V0 = (2 * D0) ^ 2 := by
    have : 2 * (2 : ℤ) * D0 ^ 2 = (2 * D0) ^ 2 := by ring
    exact hA0.trans this
  set g : ℕ := Int.gcd U0 V0 with hg_def
  have hg_pos : 0 < g := by
    apply Nat.pos_of_ne_zero
    intro hg0
    have hU0_zero : U0 = 0 := (Int.gcd_eq_zero_iff.mp (hg_def ▸ hg0)).1
    omega
  have hg_zpos : (0 : ℤ) < (g : ℤ) := Int.natCast_pos.mpr hg_pos
  have hg_ne : (g : ℤ) ≠ 0 := ne_of_gt hg_zpos
  have hgdvdU : (g : ℤ) ∣ U0 := by rw [hg_def]; exact Int.gcd_dvd_left U0 V0
  have hgdvdV : (g : ℤ) ∣ V0 := by rw [hg_def]; exact Int.gcd_dvd_right U0 V0
  obtain ⟨U, hU_eq⟩ := hgdvdU
  obtain ⟨V, hV_eq⟩ := hgdvdV
  have hgW : (g : ℤ) ∣ W0 := by
    rw [← Int.pow_dvd_pow_iff two_ne_zero, ← hP0, hU_eq, hV_eq]
    exact ⟨U ^ 2 + V ^ 2, by ring⟩
  obtain ⟨W, hW_eq⟩ := hgW
  have hg2D : (g : ℤ) ∣ 2 * D0 := by
    rw [← Int.pow_dvd_pow_iff two_ne_zero, ← hA0', hU_eq, hV_eq]
    exact ⟨U * V, by ring⟩
  obtain ⟨D, hD_eq⟩ := hg2D
  have hU_pos : 0 < U := pos_of_mul_pos_right (by rw [← hU_eq]; exact hU0) (le_of_lt hg_zpos)
  have hV_pos : 0 < V := pos_of_mul_pos_right (by rw [← hV_eq]; exact hV0) (le_of_lt hg_zpos)
  have hpyth : U ^ 2 + V ^ 2 = W ^ 2 := by
    apply (mul_right_inj' (pow_ne_zero 2 hg_ne)).mp
    calc
      (g : ℤ) ^ 2 * (U ^ 2 + V ^ 2) = ((g : ℤ) * U) ^ 2 + ((g : ℤ) * V) ^ 2 := by ring
      _ = U0 ^ 2 + V0 ^ 2 := by rw [← hU_eq, ← hV_eq]
      _ = W0 ^ 2 := hP0
      _ = ((g : ℤ) * W) ^ 2 := by rw [hW_eq]
      _ = (g : ℤ) ^ 2 * W ^ 2 := by ring
  have hUV : U * V = D ^ 2 := by
    apply (mul_right_inj' (pow_ne_zero 2 hg_ne)).mp
    calc
      (g : ℤ) ^ 2 * (U * V) = ((g : ℤ) * U) * ((g : ℤ) * V) := by ring
      _ = U0 * V0 := by rw [← hU_eq, ← hV_eq]
      _ = (2 * D0) ^ 2 := hA0'
      _ = ((g : ℤ) * D) ^ 2 := by rw [hD_eq]
      _ = (g : ℤ) ^ 2 * D ^ 2 := by ring
  have hcop : Int.gcd U V = 1 := by
    have hmul : g = g * Int.gcd U V := by
      calc
        g = Int.gcd U0 V0 := hg_def
        _ = Int.gcd ((g : ℤ) * U) ((g : ℤ) * V) := by rw [hU_eq, hV_eq]
        _ = (g : ℤ).natAbs * Int.gcd U V := Int.gcd_mul_left (g : ℤ) U V
        _ = g * Int.gcd U V := by rw [Int.natAbs_natCast]
    exact (Nat.eq_of_mul_eq_mul_left hg_pos (by linarith : g * Int.gcd U V = g * 1))
  obtain ⟨⟨x, hx_pos, hx_eq⟩, ⟨y, hy_pos, hy_eq⟩⟩ :=
    pos_sq_both_of_gcd_eq_one hU_pos hV_pos hcop hUV
  exact @not_fermat_42 x y W (ne_of_gt hx_pos) (ne_of_gt hy_pos) (by
    rw [hx_eq, hy_eq] at hpyth
    linear_combination hpyth)

end CongruentNumbers
