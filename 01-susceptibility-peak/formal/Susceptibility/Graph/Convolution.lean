module

public import Susceptibility.Graph.Digits
public import Susceptibility.Graph.Excursion

/-!
A finite convolution check for u_j = 8^j K_j (j ≥ 1). The constant
term of the auxiliary polynomial is zero, since the convolution in
the recurrence omits both endpoints.
-/

@[expose] public section
noncomputable section
open Polynomial Finset
namespace Susceptibility.Graph.ExactK
open Digits

def P (v : ℕ → ℕ) := poly v 901
def Q (v : ℕ → ℕ) := X + poly (fun i => 2*(3*i-1)*v i) 901 * X + P v * P v

def rhs (v : ℕ → ℕ) (b : ℕ) : ℕ :=
  b + b*pack (fun i => 2*(3*i-1)*v i) b 10 0 901 + (pack v b 10 0 901)^2

theorem evalP (v : ℕ → ℕ) (b : ℕ) : (P v).eval b = pack v b 10 0 901 :=
  eval_poly _ _ _ _ (by decide)

theorem evalQ (v : ℕ → ℕ) (b : ℕ) : (Q v).eval b = rhs v b := by
  rw [Q, eval_add, eval_add, eval_X, eval_mul, eval_X, eval_mul, evalP,
    eval_poly _ _ _ 10 (by decide), rhs, pow_two, mul_comm _ b]

theorem square {v : ℕ → ℕ} (h0 : v 0 = 0) {n : ℕ} (hn : 0 < n) (hu : n < 901) :
    (P v * P v).coeff n = ∑ i ∈ Icc 1 (n-1), v i * v (n-i) := by
  have he : Icc 1 (n-1) = Ico 1 n := by ext i; simp; omega
  rw [coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => (P v).coeff i * (P v).coeff j), sum_range_succ, he,
    ← sum_range_add_sum_Ico _ hn]
  simp [P, coeff_poly, h0]
  exact sum_congr rfl fun i hi => by
    have := mem_Ico.mp hi
    rw [ite_eq_left (show i < 901 by omega), ite_eq_left (show n-i < 901 by omega)]

theorem recurrence {v : ℕ → ℕ} (h0 : v 0 = 0) {n : ℕ}
    (hn : 2 ≤ n) (hu : n < 901) (h : (P v).coeff n = (Q v).coeff n) :
    v n = 2*(3*n-4)*v (n-1) + ∑ i ∈ Icc 1 (n-1), v i * v (n-i) := by
  rw [Q, coeff_add, coeff_add, coeff_X, square h0 (by omega) hu, P,
    coeff_poly, ite_eq_left hu, ← pow_one (X:ℕ[X]), coeff_mul_X_pow' _ 1,
    ite_eq_left (show 1 ≤ n by omega),
    coeff_poly, ite_eq_left (show n-1 < 901 by omega), show 3*(n-1)-1=3*n-4 by omega] at h
  simpa [show n ≠ 1 by omega] using h

theorem of_coeff (v : ℕ → ℕ) (h0 : v 0 = 0) (h1 : v 1 = 1)
    (h : ∀ i < 901, (P v).coeff i = (Q v).coeff i) (n : ℕ)
    (hn : 0 < n) (hu : n < 901) : (v n : ℝ) = 8^n * takacs n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases h' : n = 1
    · norm_num [h',h1,takacs_one]
    rw [recurrence h0 (by omega) hu (h n hu), takacs_rec hn, mul_add, Finset.mul_sum,
      Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega)]
    congr 1
    · rw [ih (n-1) (by omega) (by omega) (by omega)]
      push_cast
      have he : (8:ℝ)^n = 8^(n-1) * 8 := by rw [← pow_succ, Nat.sub_add_cancel hn]
      rw [he]
      ring
    · rw [Nat.cast_sum]
      exact sum_congr rfl fun i hi => by
        have := mem_Icc.mp hi
        rw [Nat.cast_mul, ih i (by omega) (by omega) (by omega),
          ih (n-i) (by omega) (by omega) (by omega), mul_mul_mul_comm,
          ← pow_add, Nat.add_sub_of_le (by omega)]

theorem of_test (v : ℕ → ℕ) (b : ℕ) (h0 : v 0 = 0) (h1 : v 1 = 1)
    (h : pack v 1 10 0 901 < b ∧ rhs v 1 < b ∧
      pack v b 10 0 901 % b^901 = rhs v b % b^901)
    (n : ℕ) (hn : 0 < n) (hu : n < 901) : (v n : ℝ) = 8^n * takacs n := by
  simp_rw [← evalP, ← evalQ] at h
  exact of_coeff v h0 h1 (fun _ hi => same (P v) (Q v) h.1 h.2.1 h.2.2 hi) n hn hu

end Susceptibility.Graph.ExactK
