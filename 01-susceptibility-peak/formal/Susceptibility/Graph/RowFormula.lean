module

public import Susceptibility.Graph.Table

/-!
Closed form of the triangular recurrence in §5. Multiplying by the
linear or quadratic part of the score shifts exactly one index.
-/

@[expose] public section
noncomputable section
open Finset
namespace Susceptibility.Graph.Expansion

def factor (n k : ℕ) : ℝ :=
  if 2*k ≤ n then 128^(n-2*k)*(-8)^k /
      (((n-2*k).factorial:ℝ)*k.factorial)
  else 0

def part (n k s : ℕ) := factor n k * row 0 (s+(2*n-3*k))
def series (n s : ℕ) := ∑ k ∈ range (n+1), part n k s

theorem part_zero {n k : ℕ} (h : n < 2*k) (s : ℕ) : part n k s = 0 := by
  rw [part, factor, ite_eq_right (by omega), zero_mul]

theorem linear (n k s : ℕ) :
    (↑(n+1-2*k:ℕ):ℝ)*part (n+1) k s = 128*part n k (s+2) := by
  by_cases h : 2*k ≤ n
  · rw [part, part, factor, factor, ite_eq_left (show 2*k ≤ n+1 by omega), ite_eq_left h,
      show s+(2*(n+1)-3*k) = s+2+(2*n-3*k) by omega,
      show n+1-2*k = n-2*k+1 by omega, Nat.factorial_succ, Nat.cast_mul, pow_succ]
    have hn : (0:ℝ) < ↑(n-2*k+1:ℕ) := by positivity
    field_simp
  · rw [show n+1-2*k=0 by omega, Nat.cast_zero, zero_mul, part_zero (by omega), mul_zero]

theorem quadratic (n k s : ℕ) :
    (2*((k:ℝ)+1))*part (n+2) (k+1) s = -16*part n k (s+1) := by
  by_cases h : 2*k ≤ n
  · rw [part, part, factor, factor, ite_eq_left (show 2*(k+1) ≤ n+2 by omega), ite_eq_left h,
      show s+(2*(n+2)-3*(k+1)) = s+1+(2*n-3*k) by omega,
      show n+2-2*(k+1) = n-2*k by omega, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ,
      pow_succ (-8:ℝ)]
    field_simp
    ring
  · rw [part_zero (show n+2 < 2*(k+1) by omega), part_zero (show n < 2*k by omega),
      mul_zero, mul_zero]

theorem part_succ (n k s : ℕ) :
    ((n:ℝ)+2)*part (n+2) (k+1) s =
      128*part (n+1) (k+1) (s+2) - 16*part n k (s+1) := by
  by_cases h : 2*k ≤ n
  · have hl := linear (n+1) (k+1) s
    rw [Nat.cast_sub (by omega)] at hl
    push_cast at hl
    linarith [quadratic n k s]
  · rw [part_zero (show n+2 < 2*(k+1) by omega),
      part_zero (show n+1 < 2*(k+1) by omega), part_zero (show n < 2*k by omega)]
    ring

theorem extended (n s : ℕ) :
    series n s = ∑ k ∈ range (n+2), part n k s := by
  rw [sum_range_succ, part_zero (show n < 2*(n+1) by omega), add_zero]
  rfl

theorem series_succ (n s : ℕ) :
    ((n:ℝ)+2)*series (n+2) s =
      128*series (n+1) (s+2) - 16*series n (s+1) := by
  rw [extended (n+1), extended n, series, sum_range_succ', mul_add, mul_sum]
  simp_rw [part_succ]
  rw [sum_sub_distrib, ← mul_sum, ← mul_sum,
    sum_range_succ' (fun k => part (n+1) k (s+2))]
  have hl := linear (n+1) 0 s
  rw [mul_zero, Nat.sub_zero] at hl
  push_cast at hl
  linarith

theorem row_series (n s : ℕ) : row n s = n.factorial * series n s := by
  induction n using Nat.twoStepInduction generalizing s with
  | zero => simp [series, part, factor]
  | one =>
    rw [row_one, series, sum_range_succ, part_zero (show 1 < 2*1 by decide)]
    simp [part, factor]
  | more n h0 h1 =>
    rw [row_succ, h1, h0, Nat.factorial_succ (n+1), Nat.factorial_succ n]
    push_cast
    linarith [congrArg ((((n:ℝ)+1)*n.factorial) * ·) (series_succ n s)]

theorem formula (n : ℕ) :
    realCoefficient n = ∑ k ∈ range (n/2+1), part n k 0 := by
  rw [realCoefficient, ← row_initial, row_series, mul_div_cancel_left₀ _
    (show (n.factorial:ℝ) ≠ 0 by positivity), series]
  symm
  exact sum_subset (range_mono (by omega)) fun k _ hk =>
    part_zero (by simp at hk; omega) _

end Susceptibility.Graph.Expansion
