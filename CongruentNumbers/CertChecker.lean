/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
Generated and checked by AI systems.
-/
module

public import CongruentNumbers.Defs
public import Mathlib.Data.ZMod.Basic
public import Mathlib.NumberTheory.LucasPrimality

import Mathlib.Tactic

/-!
# Verified Exact Triangle Certificate Checker & Kernel Proofs of T9a `(20M, 25M)` Witnesses

Provides:
1. Exact rational triangle certificate structure `TriangleCert` (matching `cn-triangles-1` format:
   positive integer numerators/denominators `(pa, qa, pb, qb, pc, qc)` representing
   `a = pa/qa, b = pb/qb, c = pc/qc`).
2. Pure-integer decidable checker `checkTriangleCert` and batch checker `checkTriangleCertList`
   with 100% unconditional soundness theorems:
   - `checkTriangleCert_sound : checkTriangleCert n cert = true → IsCongruent n`
   - `checkTriangleCert_elliptic : checkTriangleCert n cert = true → HasNonTwoTorsionPoint n`
   - `checkTriangleCert_curvePoint` & `checkTriangleCert_threeSquaresAP`
   - `checkTriangleCertList_sound` & `checkTriangleCertList_elliptic`
3. Structurally recursive binary modular exponentiation (`modPowAux`, `modPowFuel`, `modPow`)
   and Pratt primality certificate soundness (`prime_of_pratt` via Mathlib's `lucas_primality`),
   plus `squarefree_of_distinct_prime_list`, enabling pure-kernel (`rfl`/`decide`, ZERO
   `native_decide`) proofs of `Squarefree n` for 20M–25M integers.
4. Kernel-verified theorems for:
   - Classical hand cases: `IsCongruent 5`, `IsCongruent 6`, `IsCongruent 7`, and exact
     elliptic-curve points `(12, 36)` on `E_6` and `(25/4, 75/8)` on `E_5` matching `verify.out`.
   - T9a membership/non-membership from `verify.out` §1: `InT9aClass 20000005`,
     `InT9aClass 20000006`, `¬ Squarefree 20000004`, and `¬ InT9aClass 20000004`.
   - All 8 concrete T9a `(20M, 25M)` record witnesses — including `20,002,710`, `20,450,390`
     (with exact `verify.out` elliptic points `(20392554, 17920348992)` and
     `(25888810, 80773087200)`), `20,863,254` (integer right triangle
     `(437, 95484, 95485)`), AND ALL FIVE `left3` hard numbers (`20,300,694`, `20,723,701`,
     `21,209,893`, `22,330,205` (the largest-height certificate among the 1,406 supplied entries:
     187-character certificate; the Lean theorem proves congruence and rational-point existence,
     not extremality), and `24,424,646`), proving
     `InT9aClass n ∧ IsCongruent n ∧ HasNonTwoTorsionPoint n` for each.
-/

@[expose] public section

namespace CongruentNumbers

/-! ### Exact Triangle Certificates & Pure-Integer Checker -/

/-- Exact rational right-triangle certificate `(pa/qa, pb/qb, pc/qc)` matching `cn-triangles-1`. -/
structure TriangleCert where
  pa : ℕ
  qa : ℕ
  pb : ℕ
  qb : ℕ
  pc : ℕ
  qc : ℕ
  deriving DecidableEq, Repr

/-- Rational side lengths `(a, b, c) = (pa/qa, pb/qb, pc/qc)` encoded by a `TriangleCert`. -/
def TriangleCert.toSides (cert : TriangleCert) : ℚ × ℚ × ℚ :=
  ((cert.pa : ℚ) / (cert.qa : ℚ), (cert.pb : ℚ) / (cert.qb : ℚ), (cert.pc : ℚ) / (cert.qc : ℚ))

/-- Explicit elliptic-curve point on `E_n` induced by `cert` via `triangleToCurvePoint`. -/
def TriangleCert.toCurvePoint (n : ℕ) (cert : TriangleCert) : ℚ × ℚ :=
  let s := cert.toSides
  triangleToCurvePoint n s.1 s.2.1 s.2.2

/-- Pure-integer decidable verifier for a rational right-triangle certificate of area `n`:
1. All six numerators and denominators are strictly positive.
2. Cleared-denominator Pythagoras: `(pa * qb * qc)^2 + (pb * qa * qc)^2 = (pc * qa * qb)^2`.
3. Cleared-denominator area: `pa * pb = 2 * n * qa * qb`. -/
def checkTriangleCert (n : ℕ) (cert : TriangleCert) : Bool :=
  decide (0 < cert.pa) &&
  decide (0 < cert.qa) &&
  decide (0 < cert.pb) &&
  decide (0 < cert.qb) &&
  decide (0 < cert.pc) &&
  decide (0 < cert.qc) &&
  ((cert.pa * cert.qb * cert.qc) ^ 2 + (cert.pb * cert.qa * cert.qc) ^ 2 ==
    (cert.pc * cert.qa * cert.qb) ^ 2) &&
  (cert.pa * cert.pb == 2 * n * cert.qa * cert.qb)

/-- Batch verifier for a list of `(n, cert)` triangle certificates. -/
def checkTriangleCertList (certs : List (ℕ × TriangleCert)) : Bool :=
  certs.all (fun entry => checkTriangleCert entry.1 entry.2)

/-- Internal helper extracting the positive rational triangle equations from `checkTriangleCert`. -/
lemma checkTriangleCert_sides_valid {n : ℕ} {cert : TriangleCert}
    (h : checkTriangleCert n cert = true) :
    1 ≤ n ∧
      0 < cert.toSides.1 ∧ 0 < cert.toSides.2.1 ∧ 0 < cert.toSides.2.2 ∧
      cert.toSides.1 ^ 2 + cert.toSides.2.1 ^ 2 = cert.toSides.2.2 ^ 2 ∧
      cert.toSides.1 * cert.toSides.2.1 / 2 = (n : ℚ) := by
  simp only [checkTriangleCert, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨hpa, hqa⟩, hpb⟩, hqb⟩, hpc⟩, hqc⟩, hpyth_nat⟩, harea_nat⟩
  have hn_pos : 1 ≤ n := by
    by_contra hn0
    have hn_eq : n = 0 := by omega
    subst hn_eq
    simp only [mul_zero, zero_mul] at harea_nat
    have : 0 < cert.pa * cert.pb := Nat.mul_pos hpa hpb
    omega
  have hpa_q : (0 : ℚ) < (cert.pa : ℚ) := Nat.cast_pos.mpr hpa
  have hqa_q : (0 : ℚ) < (cert.qa : ℚ) := Nat.cast_pos.mpr hqa
  have hpb_q : (0 : ℚ) < (cert.pb : ℚ) := Nat.cast_pos.mpr hpb
  have hqb_q : (0 : ℚ) < (cert.qb : ℚ) := Nat.cast_pos.mpr hqb
  have hpc_q : (0 : ℚ) < (cert.pc : ℚ) := Nat.cast_pos.mpr hpc
  have hqc_q : (0 : ℚ) < (cert.qc : ℚ) := Nat.cast_pos.mpr hqc
  have hqa0 : (cert.qa : ℚ) ≠ 0 := ne_of_gt hqa_q
  have hqb0 : (cert.qb : ℚ) ≠ 0 := ne_of_gt hqb_q
  have hqc0 : (cert.qc : ℚ) ≠ 0 := ne_of_gt hqc_q
  simp only [TriangleCert.toSides]
  refine ⟨hn_pos, div_pos hpa_q hqa_q, div_pos hpb_q hqb_q, div_pos hpc_q hqc_q, ?_, ?_⟩
  · have hpyth_q :
        ((cert.pa : ℚ) * (cert.qb : ℚ) * (cert.qc : ℚ)) ^ 2 +
        ((cert.pb : ℚ) * (cert.qa : ℚ) * (cert.qc : ℚ)) ^ 2 =
        ((cert.pc : ℚ) * (cert.qa : ℚ) * (cert.qb : ℚ)) ^ 2 := by
      exact_mod_cast hpyth_nat
    field_simp [hqa0, hqb0, hqc0]
    linear_combination hpyth_q
  · have harea_q : (cert.pa : ℚ) * (cert.pb : ℚ) = 2 * (n : ℚ) * (cert.qa : ℚ) * (cert.qb : ℚ) := by
      exact_mod_cast harea_nat
    field_simp [hqa0, hqb0]
    linear_combination harea_q

/-- **Soundness of `checkTriangleCert`**: every accepted certificate proves `IsCongruent n`. -/
theorem checkTriangleCert_sound {n : ℕ} {cert : TriangleCert}
    (h : checkTriangleCert n cert = true) : IsCongruent n := by
  have hv := checkTriangleCert_sides_valid h
  exact ⟨_, _, _, hv.2.1, hv.2.2.1, hv.2.2.2.1, hv.2.2.2.2.1, hv.2.2.2.2.2⟩

/-- Every accepted certificate yields an explicit non-2-torsion point `cert.toCurvePoint n`
on `E_n : y^2 = x^3 - n^2 x`. -/
theorem checkTriangleCert_curvePoint {n : ℕ} {cert : TriangleCert}
    (h : checkTriangleCert n cert = true) :
    OnCurve n (cert.toCurvePoint n).1 (cert.toCurvePoint n).2 ∧
      (cert.toCurvePoint n).2 ≠ 0 := by
  have hv := checkTriangleCert_sides_valid h
  exact triangleToCurvePoint_onCurve hv.1 hv.2.1 hv.2.2.1 hv.2.2.2.1 hv.2.2.2.2.1 hv.2.2.2.2.2

/-- **Elliptic-Curve Soundness**: every accepted certificate proves `HasNonTwoTorsionPoint n`. -/
theorem checkTriangleCert_elliptic {n : ℕ} {cert : TriangleCert}
    (h : checkTriangleCert n cert = true) : HasNonTwoTorsionPoint n :=
  ⟨_, _, checkTriangleCert_curvePoint h⟩

/-- Every accepted certificate proves `IsThreeSquaresAP n`. -/
theorem checkTriangleCert_threeSquaresAP {n : ℕ} {cert : TriangleCert}
    (h : checkTriangleCert n cert = true) : IsThreeSquaresAP n :=
  (congruent_iff_three_squares_ap (checkTriangleCert_sides_valid h).1).mp
    (checkTriangleCert_sound h)

/-- **Batch Soundness**: if `checkTriangleCertList certs = true`, every `(n, cert) ∈ certs`
certifies `IsCongruent n`. -/
theorem checkTriangleCertList_sound {certs : List (ℕ × TriangleCert)}
    (h : checkTriangleCertList certs = true) :
    ∀ entry ∈ certs, IsCongruent entry.1 := by
  intro entry hmem
  rw [checkTriangleCertList, List.all_eq_true] at h
  exact checkTriangleCert_sound (h entry hmem)

/-- **Batch Elliptic Soundness**: if `checkTriangleCertList certs = true`, every
`(n, cert) ∈ certs` certifies `HasNonTwoTorsionPoint n`. -/
theorem checkTriangleCertList_elliptic {certs : List (ℕ × TriangleCert)}
    (h : checkTriangleCertList certs = true) :
    ∀ entry ∈ certs, HasNonTwoTorsionPoint entry.1 := by
  intro entry hmem
  rw [checkTriangleCertList, List.all_eq_true] at h
  exact checkTriangleCert_elliptic (h entry hmem)

/-! ### Verified Binary Modular Exponentiation & Pratt Primality Engine -/

/-- Structurally recursive binary modular exponentiation for fast pure-kernel reduction. -/
def modPowAux : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, acc, _, _, _ => acc
  | k + 1, acc, base, exp, m =>
    if exp = 0 then acc
    else
      let acc' := if exp % 2 = 1 then (acc * base) % m else acc
      modPowAux k acc' ((base * base) % m) (exp / 2) m

/-- Binary modular exponentiation with explicit recursion depth `fuel`. -/
def modPowFuel (fuel a e m : ℕ) : ℕ :=
  modPowAux fuel (1 % m) (a % m) e m

/-- Unconditional binary modular exponentiation `a ^ e % m`. -/
def modPow (a e m : ℕ) : ℕ :=
  modPowFuel (Nat.log2 e + 1) a e m

/-- Loop invariant for `modPowAux`. -/
theorem modPowAux_eq : ∀ (k acc base exp m : ℕ),
    exp < 2 ^ k →
    modPowAux k (acc % m) base exp m = (acc * base ^ exp) % m
  | 0, acc, base, exp, m, hexp => by
    have h0 : exp = 0 := by simpa using hexp
    subst h0
    simp [modPowAux]
  | k + 1, acc, base, exp, m, hexp => by
    unfold modPowAux
    split_ifs with h0 hodd
    · subst h0
      simp
    · have hdiv : exp / 2 < 2 ^ k := by
        rw [pow_succ'] at hexp
        omega
      have hacc : (acc % m * base) % m = (acc * base) % m := by
        rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
      rw [hacc, modPowAux_eq k (acc * base) ((base * base) % m) (exp / 2) m hdiv]
      have hpow : ((base * base) % m) ^ (exp / 2) % m = (base * base) ^ (exp / 2) % m :=
        (Nat.pow_mod (base * base) (exp / 2) m).symm
      rw [Nat.mul_mod, hpow, ← Nat.mul_mod]
      have hexp_eq : exp = 2 * (exp / 2) + 1 := by omega
      congr 1
      calc
        acc * base * (base * base) ^ (exp / 2)
            = acc * base * (base ^ 2) ^ (exp / 2) := by rw [sq]
        _ = acc * base * base ^ (2 * (exp / 2)) := by rw [← pow_mul]
        _ = acc * (base ^ (2 * (exp / 2)) * base) := by ring
        _ = acc * base ^ (2 * (exp / 2) + 1) := by rw [← pow_succ]
        _ = acc * base ^ exp := by rw [← hexp_eq]
    · have hdiv : exp / 2 < 2 ^ k := by
        rw [pow_succ'] at hexp
        omega
      rw [modPowAux_eq k acc ((base * base) % m) (exp / 2) m hdiv]
      have hpow : ((base * base) % m) ^ (exp / 2) % m = (base * base) ^ (exp / 2) % m :=
        (Nat.pow_mod (base * base) (exp / 2) m).symm
      rw [Nat.mul_mod, hpow, ← Nat.mul_mod]
      have hexp_eq : exp = 2 * (exp / 2) := by omega
      congr 1
      calc
        acc * (base * base) ^ (exp / 2)
            = acc * (base ^ 2) ^ (exp / 2) := by rw [sq]
        _ = acc * base ^ (2 * (exp / 2)) := by rw [← pow_mul]
        _ = acc * base ^ exp := by rw [← hexp_eq]

/-- `modPowFuel` computes `a ^ e % m` whenever `e < 2 ^ fuel`. -/
theorem modPowFuel_eq (fuel a e m : ℕ) (h : e < 2 ^ fuel) :
    modPowFuel fuel a e m = a ^ e % m := by
  unfold modPowFuel
  rw [modPowAux_eq fuel 1 (a % m) e m h, one_mul, ← Nat.pow_mod]

/-- `modPow a e m = a ^ e % m` unconditionally. -/
theorem modPow_eq (a e m : ℕ) : modPow a e m = a ^ e % m := by
  apply modPowFuel_eq
  by_cases he : e = 0
  · subst he; simp
  · exact Nat.lt_log2_self

private lemma prime_dvd_list_prod {q : ℕ} (hq : q.Prime) :
    ∀ {l : List ℕ}, q ∣ l.prod → ∃ x ∈ l, q ∣ x
  | [], h => absurd h hq.not_dvd_one
  | a :: t, h => by
    rw [List.prod_cons] at h
    rcases hq.dvd_mul.mp h with ha | ht
    · exact ⟨a, by simp, ha⟩
    · rcases prime_dvd_list_prod hq ht with ⟨x, hx, hqx⟩
      exact ⟨x, by simp [hx], hqx⟩

/-- **Pratt Primality Soundness**: given a factorization `p - 1 = ∏ (q, e) ∈ pairs, q ^ e`
into prime bases `q` and a witness `a` with `a^(p-1) ≡ 1 (mod p)` and
`a^((p-1)/q) ≢ 1 (mod p)` for each `(q, e) ∈ pairs`, `p` is prime. -/
theorem prime_of_pratt (p a : ℕ) (pairs : List (ℕ × ℕ))
    (hp : 2 ≤ p)
    (hprod : (pairs.map (fun pe => pe.1 ^ pe.2)).prod = p - 1)
    (hfac : ∀ pe ∈ pairs, Nat.Prime pe.1)
    (hfermat : modPow a (p - 1) p = 1)
    (hord : ∀ pe ∈ pairs, modPow a ((p - 1) / pe.1) p ≠ 1) :
    Nat.Prime p := by
  have h1_mod : 1 % p = 1 := Nat.mod_eq_of_lt (by omega)
  apply lucas_primality p (a : ZMod p)
  · have hmod : a ^ (p - 1) % p = 1 % p := by
      rw [← modPow_eq, hfermat, h1_mod]
    have hcast : ((a ^ (p - 1) : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) :=
      (ZMod.natCast_eq_natCast_iff' _ _ _).mpr hmod
    simpa [Nat.cast_pow, Nat.cast_one] using hcast
  · intro q hq hdvd
    rw [← hprod] at hdvd
    rcases prime_dvd_list_prod hq hdvd with ⟨_, hxmem, hq_dvd_x⟩
    rw [List.mem_map] at hxmem
    rcases hxmem with ⟨pe, hpe_mem, rfl⟩
    have hq_dvd_pe : q ∣ pe.1 := hq.dvd_of_dvd_pow hq_dvd_x
    have hq_eq : q = pe.1 :=
      (Nat.prime_dvd_prime_iff_eq hq (hfac pe hpe_mem)).mp hq_dvd_pe
    intro hbad
    have hcast : ((a ^ ((p - 1) / q) : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by
      simpa [Nat.cast_pow, Nat.cast_one] using hbad
    have hmod : a ^ ((p - 1) / q) % p = 1 % p :=
      (ZMod.natCast_eq_natCast_iff' _ _ _).mp hcast
    rw [← modPow_eq, h1_mod, hq_eq] at hmod
    exact hord pe hpe_mem hmod

/-- **Squarefreeness from Distinct Prime Factorization**: if `ps` is a duplicate-free list of
primes whose product is `n`, then `Squarefree n`. -/
theorem squarefree_of_distinct_prime_list {n : ℕ} (ps : List ℕ)
    (hprod : ps.prod = n)
    (hprime : ∀ p ∈ ps, Nat.Prime p)
    (hnodup : ps.Nodup) :
    Squarefree n := by
  subst hprod
  induction ps with
  | nil => simp
  | cons p rest ih =>
    rw [List.nodup_cons] at hnodup
    rcases hnodup with ⟨hp_not_mem, hrest_nodup⟩
    have hp_prime : Nat.Prime p := hprime p (by simp)
    have hrest_prime : ∀ q ∈ rest, Nat.Prime q := fun q hq => hprime q (by simp [hq])
    have hrest_sf : Squarefree rest.prod := ih hrest_prime hrest_nodup
    have hcop : Nat.Coprime p rest.prod := by
      apply Nat.coprime_list_prod_right_iff.mpr
      intro q hq
      have hq_prime : Nat.Prime q := hrest_prime q hq
      have hne : p ≠ q := fun heq => hp_not_mem (heq ▸ hq)
      exact (Nat.coprime_primes hp_prime hq_prime).mpr hne
    rw [List.prod_cons]
    exact (Nat.squarefree_mul_iff.mpr ⟨hcop, hp_prime.squarefree, hrest_sf⟩)

/-! ### Classical Hand Cases (`5`, `6`, `7`) & Exact `verify.out` Points -/

/-- Exact triangle certificate for `n = 5`: `(3/2, 20/3, 41/6)`. -/
def cert5 : TriangleCert := ⟨3, 2, 20, 3, 41, 6⟩

/-- Exact triangle certificate for `n = 6`: `(3, 4, 5)`. -/
def cert6 : TriangleCert := ⟨3, 1, 4, 1, 5, 1⟩

/-- Exact triangle certificate for `n = 7`: `(35/12, 24/5, 337/60)`. -/
def cert7 : TriangleCert := ⟨35, 12, 24, 5, 337, 60⟩

theorem isCongruent_5 : IsCongruent 5 :=
  checkTriangleCert_sound (cert := cert5) (by decide)

theorem isCongruent_6 : IsCongruent 6 :=
  checkTriangleCert_sound (cert := cert6) (by decide)

theorem isCongruent_7 : IsCongruent 7 :=
  checkTriangleCert_sound (cert := cert7) (by decide)

/-- Matches `verify.out` §1: the `3-4-5` triangle yields `(12, 36)` on `E_6`. -/
theorem verify_point_E6 :
    cert6.toCurvePoint 6 = (12, 36) ∧ OnCurve 6 12 36 ∧ (36 : ℚ) ≠ 0 := by
  refine ⟨?_, ?_, by norm_num⟩
  · simp only [cert6, TriangleCert.toCurvePoint, TriangleCert.toSides, triangleToCurvePoint]
    norm_num
  · simp only [OnCurve]
    norm_num

/-- Matches `verify.out` §1: the `(3/2, 20/3, 41/6)` triangle yields `(25/4, 75/8)` on `E_5`. -/
theorem verify_point_E5 :
    cert5.toCurvePoint 5 = (25 / 4, 75 / 8) ∧ OnCurve 5 (25 / 4) (75 / 8) ∧ (75 / 8 : ℚ) ≠ 0 := by
  refine ⟨?_, ?_, by norm_num⟩
  · simp only [cert5, TriangleCert.toCurvePoint, TriangleCert.toSides, triangleToCurvePoint]
    norm_num
  · simp only [OnCurve]
    norm_num

/-! ### Kernel-Verified Pratt Primality Certificates for All T9a Witness Prime Factors -/

private theorem prime_107 : Nat.Prime 107 :=
  prime_of_pratt 107 2 [(2, 1), (53, 1)] (by decide) (by decide)
    (by intro pe hpe; simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
        rcases hpe with rfl | rfl <;> decide)
    (by decide)
    (by intro pe hpe; simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
        rcases hpe with rfl | rfl <;> decide)

private theorem prime_109 : Nat.Prime 109 :=
  prime_of_pratt 109 6 [(2, 2), (3, 3)] (by decide) (by decide)
    (by intro pe hpe; simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
        rcases hpe with rfl | rfl <;> decide)
    (by decide)
    (by intro pe hpe; simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
        rcases hpe with rfl | rfl <;> decide)

private theorem prime_193 : Nat.Prime 193 :=
  prime_of_pratt 193 5 [(2, 6), (3, 1)] (by decide) (by decide)
    (by intro pe hpe; simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
        rcases hpe with rfl | rfl <;> decide)
    (by decide)
    (by intro pe hpe; simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
        rcases hpe with rfl | rfl <;> decide)

private theorem prime_269 : Nat.Prime 269 :=
  prime_of_pratt 269 2 [(2, 2), (67, 1)] (by decide) (by decide)
    (by intro pe hpe; simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
        rcases hpe with rfl | rfl <;> decide)
    (by decide)
    (by intro pe hpe; simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
        rcases hpe with rfl | rfl <;> decide)

private theorem prime_271 : Nat.Prime 271 :=
  prime_of_pratt 271 6 [(2, 1), (3, 3), (5, 1)] (by decide) (by decide)
    (by intro pe hpe; simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
        rcases hpe with rfl | rfl | rfl <;> decide)
    (by decide)
    (by intro pe hpe; simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
        rcases hpe with rfl | rfl | rfl <;> decide)

private theorem prime_431 : Nat.Prime 431 :=
  prime_of_pratt 431 7 [(2, 1), (5, 1), (43, 1)] (by decide) (by decide)
    (by intro pe hpe; simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
        rcases hpe with rfl | rfl | rfl <;> decide)
    (by decide)
    (by intro pe hpe; simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
        rcases hpe with rfl | rfl | rfl <;> decide)

private theorem prime_773 : Nat.Prime 773 :=
  prime_of_pratt 773 2 [(2, 2), (193, 1)] (by decide) (by decide)
    (by intro pe hpe; simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
        rcases hpe with rfl | rfl
        · decide
        · exact prime_193)
    (by decide)
    (by intro pe hpe; simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
        rcases hpe with rfl | rfl <;> decide)

private theorem prime_857 : Nat.Prime 857 :=
  prime_of_pratt 857 3 [(2, 3), (107, 1)] (by decide) (by decide)
    (by intro pe hpe; simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
        rcases hpe with rfl | rfl
        · decide
        · exact prime_107)
    (by decide)
    (by intro pe hpe; simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
        rcases hpe with rfl | rfl <;> decide)

private theorem prime_1117 : Nat.Prime 1117 :=
  prime_of_pratt 1117 2 [(2, 2), (3, 2), (31, 1)] (by decide) (by decide)
    (by intro pe hpe; simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
        rcases hpe with rfl | rfl | rfl <;> decide)
    (by decide)
    (by intro pe hpe; simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
        rcases hpe with rfl | rfl | rfl <;> decide)

private theorem prime_1163 : Nat.Prime 1163 :=
  prime_of_pratt 1163 5 [(2, 1), (7, 1), (83, 1)] (by decide) (by decide)
    (by intro pe hpe; simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
        rcases hpe with rfl | rfl | rfl <;> decide)
    (by decide)
    (by intro pe hpe; simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
        rcases hpe with rfl | rfl | rfl <;> decide)

private theorem prime_1609 : Nat.Prime 1609 :=
  prime_of_pratt 1609 7 [(2, 3), (3, 1), (67, 1)] (by decide) (by decide)
    (by intro pe hpe; simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
        rcases hpe with rfl | rfl | rfl <;> decide)
    (by decide)
    (by intro pe hpe; simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
        rcases hpe with rfl | rfl | rfl <;> decide)

private theorem prime_2441 : Nat.Prime 2441 :=
  prime_of_pratt 2441 6 [(2, 3), (5, 1), (61, 1)] (by decide) (by decide)
    (by intro pe hpe; simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
        rcases hpe with rfl | rfl | rfl <;> decide)
    (by decide)
    (by intro pe hpe; simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
        rcases hpe with rfl | rfl | rfl <;> decide)

private theorem prime_5003 : Nat.Prime 5003 :=
  prime_of_pratt 5003 2 [(2, 1), (41, 1), (61, 1)] (by decide) (by decide)
    (by intro pe hpe; simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
        rcases hpe with rfl | rfl | rfl <;> decide)
    (by decide)
    (by intro pe hpe; simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
        rcases hpe with rfl | rfl | rfl <;> decide)

private theorem prime_18553 : Nat.Prime 18553 :=
  prime_of_pratt 18553 5 [(2, 3), (3, 1), (773, 1)] (by decide) (by decide)
    (by intro pe hpe; simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
        rcases hpe with rfl | rfl | rfl
        · decide
        · decide
        · exact prime_773)
    (by decide)
    (by intro pe hpe; simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
        rcases hpe with rfl | rfl | rfl <;> decide)

private theorem prime_24749 : Nat.Prime 24749 :=
  prime_of_pratt 24749 2 [(2, 2), (23, 1), (269, 1)] (by decide) (by decide)
    (by intro pe hpe; simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
        rcases hpe with rfl | rfl | rfl
        · decide
        · decide
        · exact prime_269)
    (by decide)
    (by intro pe hpe; simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
        rcases hpe with rfl | rfl | rfl <;> decide)

private theorem prime_37217 : Nat.Prime 37217 :=
  prime_of_pratt 37217 3 [(2, 5), (1163, 1)] (by decide) (by decide)
    (by intro pe hpe; simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
        rcases hpe with rfl | rfl
        · decide
        · exact prime_1163)
    (by decide)
    (by intro pe hpe; simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
        rcases hpe with rfl | rfl <;> decide)

private theorem prime_97561 : Nat.Prime 97561 :=
  prime_of_pratt 97561 11 [(2, 3), (3, 2), (5, 1), (271, 1)] (by decide) (by decide)
    (by intro pe hpe; simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
        rcases hpe with rfl | rfl | rfl | rfl
        · decide
        · decide
        · decide
        · exact prime_271)
    (by decide)
    (by intro pe hpe; simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
        rcases hpe with rfl | rfl | rfl | rfl <;> decide)

private theorem prime_140977 : Nat.Prime 140977 :=
  prime_of_pratt 140977 5 [(2, 4), (3, 2), (11, 1), (89, 1)] (by decide) (by decide)
    (by intro pe hpe; simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
        rcases hpe with rfl | rfl | rfl | rfl <;> decide)
    (by decide)
    (by intro pe hpe; simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
        rcases hpe with rfl | rfl | rfl | rfl <;> decide)

private theorem prime_769231 : Nat.Prime 769231 :=
  prime_of_pratt 769231 11 [(2, 1), (3, 3), (5, 1), (7, 1), (11, 1), (37, 1)] (by decide) (by decide)
    (by intro pe hpe; simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
        rcases hpe with rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
    (by decide)
    (by intro pe hpe; simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
        rcases hpe with rfl | rfl | rfl | rfl | rfl | rfl <;> decide)

private theorem prime_3383449 : Nat.Prime 3383449 :=
  prime_of_pratt 3383449 7 [(2, 3), (3, 1), (140977, 1)] (by decide) (by decide)
    (by intro pe hpe; simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
        rcases hpe with rfl | rfl | rfl
        · decide
        · decide
        · exact prime_140977)
    (by decide)
    (by intro pe hpe; simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
        rcases hpe with rfl | rfl | rfl <;> decide)

private theorem prime_4466041 : Nat.Prime 4466041 :=
  prime_of_pratt 4466041 13 [(2, 3), (3, 1), (5, 1), (37217, 1)] (by decide) (by decide)
    (by intro pe hpe; simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
        rcases hpe with rfl | rfl | rfl | rfl
        · decide
        · decide
        · decide
        · exact prime_37217)
    (by decide)
    (by intro pe hpe; simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
        rcases hpe with rfl | rfl | rfl | rfl <;> decide)

/-! ### T9a Membership / Non-Membership Checks (`verify.out` §1) -/

/-- `20,000,005 = 5 * 41 * 97561` is the first number in T9a (class `5 (mod 8)`). -/
theorem inT9aClass_20000005 : InT9aClass 20000005 := by
  refine ⟨by decide, by decide, ?_, Or.inl (by decide)⟩
  apply squarefree_of_distinct_prime_list [5, 41, 97561] (by decide) _ (by decide)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · decide
  · decide
  · exact prime_97561

/-- `20,000,006 = 2 * 13 * 769231` is the first class `6 (mod 16)` number in T9a. -/
theorem inT9aClass_20000006 : InT9aClass 20000006 := by
  refine ⟨by decide, by decide, ?_, Or.inr (by decide)⟩
  apply squarefree_of_distinct_prime_list [2, 13, 769231] (by decide) _ (by decide)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · decide
  · decide
  · exact prime_769231

/-- `20,000,004` is not squarefree because `2^2 ∣ 20,000,004` (`verify.out` §1). -/
theorem not_squarefree_20000004 : ¬ Squarefree 20000004 := by
  intro hsf
  have hunit : IsUnit (2 : ℕ) := hsf 2 ⟨5000001, by decide⟩
  simp at hunit

/-- `20,000,004` is not in `InT9aClass` (`verify.out` §1). -/
theorem not_inT9aClass_20000004 : ¬ InT9aClass 20000004 :=
  fun h => not_squarefree_20000004 h.2.2.1

/-! ### Exact T9a `(20M, 25M)` Record Witnesses (`past3` & ALL 5 `left3` Certificates) -/

/-- `past3` batch-2 certificate for `n = 20,002,710` (first small-slope number of T9a). -/
def cert20002710 : TriangleCert := ⟨11424, 13, 364195, 8, 4735417, 104⟩

/-- `past3` batch-3 certificate for `n = 20,450,390` (README worked example). -/
def cert20450390 : TriangleCert := ⟨3120, 1, 2045039, 156, 2102161, 156⟩

/-- `past3` batch-2 certificate for `n = 20,863,254` (integer right triangle `(437, 95484, 95485)`; theorem proves congruence and curve-point existence, not side-length extremality). -/
def cert20863254 : TriangleCert := ⟨437, 1, 95484, 1, 95485, 1⟩

/-- `left3` follow-up certificate #1 (`n = 20,300,694`). -/
def cert20300694 : TriangleCert :=
  ⟨162960937547013695416372801,
   17776634628786933912060,
   721756039897614273093905939280,
   162960937547013695416372801,
   29493292812419705209195448256589925446129435641705601,
   2896897045537828524025774439918356566866309880060⟩

/-- `left3` follow-up certificate #2 (`n = 20,723,701`). -/
def cert20723701 : TriangleCert :=
  ⟨9595663141328887383352753,
   2459095495383763661700,
   101923119553559996759471903400,
   9595663141328887383352753,
   267016625136778991014108746979060550482814268102241,
   23596652006061882101321191324370119114055660100⟩

/-- `left3` follow-up certificate #3 (`n = 21,209,893`). -/
def cert21209893 : TriangleCert :=
  ⟨1193413724593701266110551321917,
   177131195417955500801692470,
   7513867403553852901530623015211420,
   1193413724593701266110551321917,
   1949320705480511849178591082029412002771544202606729626056361,
   211390799665477025665348463889280548312775875829404864990⟩

/-- `left3` follow-up certificate #4 (`n = 22,330,205`; largest-height 187-char certificate
among the 1,406 supplied entries). -/
def cert22330205 : TriangleCert :=
  ⟨292489389464630472124889629989123409581899040210899,
   99060154722796509280445566381281448614182871564,
   990601547227965092804455663812814486141828715640,
   65491872883529388137030007111247614964103339,
   99981341316384179882516178246270660014875550332724554625306652311012595464089710013127735704561,
   6487635060928142358833676335604874137942804878333490145213375398426063676854077527460552196⟩

/-- `left3` follow-up certificate #5 (`n = 24,424,646`). -/
def cert24424646 : TriangleCert :=
  ⟨565962432708953,
   36202121670,
   1768448012477357640,
   565962432708953,
   326648869367247194934258845041,
   20489040849578704204311510⟩

/-- `20,002,710 = 2 * 3 * 5 * 7 * 13 * 17 * 431` is in `InT9aClass`, is congruent, and has
the exact `verify.out` elliptic point `(20392554, 17920348992)` on `E_{20002710}`. -/
theorem witness_20002710 :
    InT9aClass 20002710 ∧ IsCongruent 20002710 ∧ HasNonTwoTorsionPoint 20002710 ∧
      cert20002710.toCurvePoint 20002710 = (20392554, 17920348992) ∧
      OnCurve 20002710 20392554 17920348992 := by
  have hcheck : checkTriangleCert 20002710 cert20002710 = true := by decide
  have hin : InT9aClass 20002710 := by
    refine ⟨by decide, by decide, ?_, Or.inr (by decide)⟩
    apply squarefree_of_distinct_prime_list [2, 3, 5, 7, 13, 17, 431] (by decide) _ (by decide)
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
    · exact prime_431
  have hpt : cert20002710.toCurvePoint 20002710 = (20392554, 17920348992) := by
    simp only [cert20002710, TriangleCert.toCurvePoint, TriangleCert.toSides, triangleToCurvePoint]
    norm_num
  have hon : OnCurve 20002710 20392554 17920348992 := by
    have hcp := (checkTriangleCert_curvePoint hcheck).1
    rwa [hpt] at hcp
  exact ⟨hin, checkTriangleCert_sound hcheck, checkTriangleCert_elliptic hcheck, hpt, hon⟩

/-- `20,450,390 = 2 * 5 * 31 * 41 * 1609` is in `InT9aClass`, is congruent, and has
the exact `verify.out` elliptic point `(25888810, 80773087200)` on `E_{20450390}`. -/
theorem witness_20450390 :
    InT9aClass 20450390 ∧ IsCongruent 20450390 ∧ HasNonTwoTorsionPoint 20450390 ∧
      cert20450390.toCurvePoint 20450390 = (25888810, 80773087200) ∧
      OnCurve 20450390 25888810 80773087200 := by
  have hcheck : checkTriangleCert 20450390 cert20450390 = true := by decide
  have hin : InT9aClass 20450390 := by
    refine ⟨by decide, by decide, ?_, Or.inr (by decide)⟩
    apply squarefree_of_distinct_prime_list [2, 5, 31, 41, 1609] (by decide) _ (by decide)
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · decide
    · decide
    · decide
    · decide
    · exact prime_1609
  have hpt : cert20450390.toCurvePoint 20450390 = (25888810, 80773087200) := by
    simp only [cert20450390, TriangleCert.toCurvePoint, TriangleCert.toSides, triangleToCurvePoint]
    norm_num
  have hon : OnCurve 20450390 25888810 80773087200 := by
    have hcp := (checkTriangleCert_curvePoint hcheck).1
    rwa [hpt] at hcp
  exact ⟨hin, checkTriangleCert_sound hcheck, checkTriangleCert_elliptic hcheck, hpt, hon⟩

/-- `20,863,254 = 2 * 3 * 19 * 23 * 73 * 109` (integer right triangle `(437, 95484, 95485)`;
proves congruence and rational-point existence, not side-length extremality) satisfies
`InT9aClass`, `IsCongruent`, and `HasNonTwoTorsionPoint`. -/
theorem witness_20863254 :
    InT9aClass 20863254 ∧ IsCongruent 20863254 ∧ HasNonTwoTorsionPoint 20863254 := by
  have hcheck : checkTriangleCert 20863254 cert20863254 = true := by decide
  have hin : InT9aClass 20863254 := by
    refine ⟨by decide, by decide, ?_, Or.inr (by decide)⟩
    apply squarefree_of_distinct_prime_list [2, 3, 19, 23, 73, 109] (by decide) _ (by decide)
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
    · decide
    · decide
    · decide
    · decide
    · decide
    · exact prime_109
  exact ⟨hin, checkTriangleCert_sound hcheck, checkTriangleCert_elliptic hcheck⟩

/-- `left3` #1: `20,300,694 = 2 * 3 * 3383449` satisfies `InT9aClass`, `IsCongruent`, and
`HasNonTwoTorsionPoint`. -/
theorem witness_20300694 :
    InT9aClass 20300694 ∧ IsCongruent 20300694 ∧ HasNonTwoTorsionPoint 20300694 := by
  have hcheck : checkTriangleCert 20300694 cert20300694 = true := by decide
  have hin : InT9aClass 20300694 := by
    refine ⟨by decide, by decide, ?_, Or.inr (by decide)⟩
    apply squarefree_of_distinct_prime_list [2, 3, 3383449] (by decide) _ (by decide)
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · decide
    · decide
    · exact prime_3383449
  exact ⟨hin, checkTriangleCert_sound hcheck, checkTriangleCert_elliptic hcheck⟩

/-- `left3` #2: `20,723,701 = 1117 * 18553` satisfies `InT9aClass`, `IsCongruent`, and
`HasNonTwoTorsionPoint`. -/
theorem witness_20723701 :
    InT9aClass 20723701 ∧ IsCongruent 20723701 ∧ HasNonTwoTorsionPoint 20723701 := by
  have hcheck : checkTriangleCert 20723701 cert20723701 = true := by decide
  have hin : InT9aClass 20723701 := by
    refine ⟨by decide, by decide, ?_, Or.inl (by decide)⟩
    apply squarefree_of_distinct_prime_list [1117, 18553] (by decide) _ (by decide)
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact prime_1117
    · exact prime_18553
  exact ⟨hin, checkTriangleCert_sound hcheck, checkTriangleCert_elliptic hcheck⟩

/-- `left3` #3: `21,209,893 = 857 * 24749` satisfies `InT9aClass`, `IsCongruent`, and
`HasNonTwoTorsionPoint`. -/
theorem witness_21209893 :
    InT9aClass 21209893 ∧ IsCongruent 21209893 ∧ HasNonTwoTorsionPoint 21209893 := by
  have hcheck : checkTriangleCert 21209893 cert21209893 = true := by decide
  have hin : InT9aClass 21209893 := by
    refine ⟨by decide, by decide, ?_, Or.inl (by decide)⟩
    apply squarefree_of_distinct_prime_list [857, 24749] (by decide) _ (by decide)
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact prime_857
    · exact prime_24749
  exact ⟨hin, checkTriangleCert_sound hcheck, checkTriangleCert_elliptic hcheck⟩

/-- `left3` #4: `22,330,205 = 5 * 4466041` (the largest-height 187-character certificate among
the 1,406 supplied entries; this theorem proves `InT9aClass`, `IsCongruent`, and
`HasNonTwoTorsionPoint`, not extremality). -/
theorem witness_22330205 :
    InT9aClass 22330205 ∧ IsCongruent 22330205 ∧ HasNonTwoTorsionPoint 22330205 := by
  have hcheck : checkTriangleCert 22330205 cert22330205 = true := by decide
  have hin : InT9aClass 22330205 := by
    refine ⟨by decide, by decide, ?_, Or.inl (by decide)⟩
    apply squarefree_of_distinct_prime_list [5, 4466041] (by decide) _ (by decide)
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · decide
    · exact prime_4466041
  exact ⟨hin, checkTriangleCert_sound hcheck, checkTriangleCert_elliptic hcheck⟩

/-- `left3` #5: `24,424,646 = 2 * 2441 * 5003` satisfies `InT9aClass`, `IsCongruent`, and
`HasNonTwoTorsionPoint`. -/
theorem witness_24424646 :
    InT9aClass 24424646 ∧ IsCongruent 24424646 ∧ HasNonTwoTorsionPoint 24424646 := by
  have hcheck : checkTriangleCert 24424646 cert24424646 = true := by decide
  have hin : InT9aClass 24424646 := by
    refine ⟨by decide, by decide, ?_, Or.inr (by decide)⟩
    apply squarefree_of_distinct_prime_list [2, 2441, 5003] (by decide) _ (by decide)
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · decide
    · exact prime_2441
    · exact prime_5003
  exact ⟨hin, checkTriangleCert_sound hcheck, checkTriangleCert_elliptic hcheck⟩

/-- The complete `left3` follow-up certificate list (all 5 numbers that `past3` left unresolved). -/
def left3Certs : List (ℕ × TriangleCert) :=
  [ (20300694, cert20300694),
    (20723701, cert20723701),
    (21209893, cert21209893),
    (22330205, cert22330205),
    (24424646, cert24424646) ]

/-- **Batch Kernel Verification of `left3`**: all 5 `left3` follow-up certificates pass
`checkTriangleCertList` in the Lean kernel (zero `native_decide`), proving `IsCongruent n`
and `HasNonTwoTorsionPoint n` for every `n ∈ {20300694, 20723701, 21209893, 22330205, 24424646}`. -/
theorem left3_all_five_certified :
    checkTriangleCertList left3Certs = true ∧
      ∀ n ∈ [20300694, 20723701, 21209893, 22330205, 24424646],
        InT9aClass n ∧ IsCongruent n ∧ HasNonTwoTorsionPoint n := by
  refine ⟨by decide, ?_⟩
  intro n hn
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl
  · exact witness_20300694
  · exact witness_20723701
  · exact witness_21209893
  · exact witness_22330205
  · exact witness_24424646

/-- **Combined Kernel Verification of All 8 T9a Record Witnesses** (`20,002,710`, `20,450,390`,
`20,863,254`, plus all 5 `left3` hard numbers). -/
theorem t9a_record_witnesses_certified :
    ∀ n ∈ [20002710, 20450390, 20863254, 20300694, 20723701, 21209893, 22330205, 24424646],
      InT9aClass n ∧ IsCongruent n ∧ HasNonTwoTorsionPoint n := by
  intro n hn
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨witness_20002710.1, witness_20002710.2.1, witness_20002710.2.2.1⟩
  · exact ⟨witness_20450390.1, witness_20450390.2.1, witness_20450390.2.2.1⟩
  · exact witness_20863254
  · exact witness_20300694
  · exact witness_20723701
  · exact witness_21209893
  · exact witness_22330205
  · exact witness_24424646

end CongruentNumbers
