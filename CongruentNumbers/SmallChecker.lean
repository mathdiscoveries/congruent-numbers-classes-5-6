/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
Generated and checked by AI systems.
-/
module

public import CongruentNumbers.CertChecker

import Mathlib.Tactic

/-!
# Verified Bool Checker for the Small-Slope Set `S` of T9a

A pure-kernel Bool checker for one entry `(n, cert)` of the set `S` of the 1,406 numbers of T9a
whose slope was flagged small (`cert/data/range3/r1/small.txt`), with soundness theorems:

1. `sqfCheck n`: squarefreeness of `n` by trial division (`d * d ∤ n` for `d = 2` and every odd
   `3 ≤ d` with `d * d ≤ n`), structurally recursive on fuel, so the kernel evaluates it by
   `decide +kernel` with GMP-accelerated `Nat` arithmetic. `sqfCheck_sound` proves
   `sqfCheck n = true → Squarefree n`.
2. `t9aCheck n`: the four conjuncts of `InT9aClass n`; `t9aCheck_sound`.
3. `smallEntryOK (n, cert)`: `t9aCheck n && checkTriangleCert n cert`; `smallEntryOK_sound` gives
   `InT9aClass n ∧ IsCongruent n ∧ HasNonTwoTorsionPoint n`.
4. `smallChunkOK l`: every entry of a chunk passes; `smallChunkOK_sound`, `smallChunkOK_append`.
5. `strictlyIncreasing l`: adjacent `<` check (linear time); `strictlyIncreasing_nodup`.

The chunk modules `CongruentNumbers/Small/ChunkNN.lean` are written by `scripts/gen_small.py`;
each runs `smallChunkOK` once in the kernel.
-/

@[expose] public section

namespace CongruentNumbers

/-! ### Squarefreeness by trial division -/

/-- Trial division by odd `d, d + 2, d + 4, …` while `d * d ≤ n`: `true` when no such `d` has
`d * d ∣ n`. Out of fuel it answers `false` (fail-closed). -/
def sqfOddAux : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | k + 1, d, n => decide (n < d * d) || (decide (n % (d * d) ≠ 0) && sqfOddAux k (d + 2) n)

/-- Squarefreeness checker: `0 < n`, `4 ∤ n`, and no odd `d ≥ 3` with `d * d ≤ n` has
`d * d ∣ n` (fuel `n` is always enough). -/
def sqfCheck (n : ℕ) : Bool :=
  decide (0 < n) && decide (n % 4 ≠ 0) && sqfOddAux n 3 n

/-- Invariant of `sqfOddAux`: acceptance rules out `m * m ∣ n` for every odd `m ≥ d` with
`m * m ≤ n`. -/
theorem sqfOddAux_sound : ∀ (k d n : ℕ), sqfOddAux k d n = true → d % 2 = 1 →
    ∀ m, d ≤ m → m % 2 = 1 → m * m ≤ n → n % (m * m) ≠ 0
  | 0, _, _, h, _, _, _, _, _ => by simp [sqfOddAux] at h
  | k + 1, d, n, h, hd, m, hdm, hm, hmn => by
    simp only [sqfOddAux, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with hlt | ⟨hmod, hrest⟩
    · exact absurd (lt_of_lt_of_le hlt (Nat.mul_le_mul hdm hdm)) (not_lt.mpr hmn)
    · rcases Nat.eq_or_lt_of_le hdm with rfl | hlt
      · exact hmod
      · exact sqfOddAux_sound k (d + 2) n hrest (by omega) m (by omega) hm hmn

/-- **Soundness of `sqfCheck`**: `sqfCheck n = true → Squarefree n`. -/
theorem sqfCheck_sound {n : ℕ} (h : sqfCheck n = true) : Squarefree n := by
  simp only [sqfCheck, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hpos, h4⟩, hodd⟩ := h
  rw [Nat.squarefree_iff_prime_squarefree]
  intro p hp hdvd
  have hle : p * p ≤ n := Nat.le_of_dvd hpos hdvd
  have hzero : n % (p * p) = 0 := Nat.mod_eq_zero_of_dvd hdvd
  rcases hp.eq_two_or_odd with h2 | hpodd
  · subst h2
    omega
  · have hp3 : 3 ≤ p := by
      have := hp.two_le
      omega
    exact sqfOddAux_sound n 3 n hodd rfl p hp3 hpodd hle hzero

/-! ### Membership in T9a, entry and chunk checkers -/

/-- Bool form of `InT9aClass n`. -/
def t9aCheck (n : ℕ) : Bool :=
  decide (20000000 < n) && decide (n < 25000000) && sqfCheck n &&
    (decide (n % 8 = 5) || decide (n % 16 = 6))

/-- **Soundness of `t9aCheck`**: `t9aCheck n = true → InT9aClass n`. -/
theorem t9aCheck_sound {n : ℕ} (h : t9aCheck n = true) : InT9aClass n := by
  simp only [t9aCheck, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hlo, hhi⟩, hsf⟩, hcls⟩ := h
  exact ⟨hlo, hhi, sqfCheck_sound hsf, hcls⟩

/-- One entry `(n, cert)` of `S`: `n` is in T9a and `cert` is a rational right triangle of area
`n`. -/
def smallEntryOK (e : ℕ × TriangleCert) : Bool :=
  t9aCheck e.1 && checkTriangleCert e.1 e.2

/-- **Soundness of `smallEntryOK`**. -/
theorem smallEntryOK_sound {e : ℕ × TriangleCert} (h : smallEntryOK e = true) :
    InT9aClass e.1 ∧ IsCongruent e.1 ∧ HasNonTwoTorsionPoint e.1 := by
  simp only [smallEntryOK, Bool.and_eq_true] at h
  exact ⟨t9aCheck_sound h.1, checkTriangleCert_sound h.2, checkTriangleCert_elliptic h.2⟩

/-- A chunk of `S`: every entry passes `smallEntryOK`. -/
def smallChunkOK (l : List (ℕ × TriangleCert)) : Bool :=
  l.all smallEntryOK

/-- **Soundness of `smallChunkOK`**. -/
theorem smallChunkOK_sound {l : List (ℕ × TriangleCert)} (h : smallChunkOK l = true) :
    ∀ e ∈ l, InT9aClass e.1 ∧ IsCongruent e.1 ∧ HasNonTwoTorsionPoint e.1 := by
  intro e he
  rw [smallChunkOK, List.all_eq_true] at h
  exact smallEntryOK_sound (h e he)

/-- Chunks concatenate: two accepted chunks give an accepted list. -/
theorem smallChunkOK_append {l₁ l₂ : List (ℕ × TriangleCert)} (h₁ : smallChunkOK l₁ = true)
    (h₂ : smallChunkOK l₂ = true) : smallChunkOK (l₁ ++ l₂) = true := by
  rw [smallChunkOK, List.all_append, Bool.and_eq_true]
  exact ⟨h₁, h₂⟩

/-! ### Strictly increasing lists (linear-time duplicate check) -/

/-- Adjacent-pair check `a₀ < a₁ < a₂ < …`. -/
def strictlyIncreasing : List ℕ → Bool
  | a :: b :: rest => decide (a < b) && strictlyIncreasing (b :: rest)
  | _ => true

/-- An accepted list is pairwise strictly increasing. -/
theorem strictlyIncreasing_pairwise :
    ∀ l : List ℕ, strictlyIncreasing l = true → l.Pairwise (· < ·)
  | [], _ => List.Pairwise.nil
  | [_], _ => List.pairwise_singleton _ _
  | a :: b :: rest, h => by
    simp only [strictlyIncreasing, Bool.and_eq_true, decide_eq_true_eq] at h
    have ih := strictlyIncreasing_pairwise (b :: rest) h.2
    refine List.Pairwise.cons ?_ ih
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact h.1
    · exact lt_trans h.1 (List.rel_of_pairwise_cons ih hx)

/-- An accepted list has no duplicates. -/
theorem strictlyIncreasing_nodup {l : List ℕ} (h : strictlyIncreasing l = true) : l.Nodup :=
  (strictlyIncreasing_pairwise l h).imp (fun hab => Nat.ne_of_lt hab)

end CongruentNumbers
