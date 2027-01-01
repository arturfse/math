module

public import Susceptibility.Graph.Certificate
public import Mathlib.Algebra.Ring.GeomSum

/-!
Pack a polynomial evaluation in base 2^(k+1). A negative coefficient
of magnitude below 2^k sets the top bit of its digit unless borrowing
occurred lower down. Reading from the constant coefficient upwards
excludes any such borrowing.
-/

@[expose] public section
noncomputable section
open Polynomial Finset
namespace Susceptibility.Graph.Packed

def mask (k n : ℕ) := 2^k * (((2^(k+1))^n - 1) / (2^(k+1)-1))

theorem mask_eq (k n : ℕ) : mask k n = 2^k * ∑ i ∈ range n, (2^(k+1))^i := by
  have h : 1 < (2 : ℕ)^(k+1) := one_lt_pow₀ (by decide) (by omega)
  unfold mask
  rw [← geom_sum_mul_of_one_le h.le, Nat.mul_div_cancel _ (by omega)]

theorem mask_succ (k n : ℕ) : mask k (n+1) = 2^(k+1)*mask k n + 2^k := by
  rw [mask_eq, mask_eq, geom_sum_succ]
  ring

theorem mask_bit (k n i : ℕ) (hi : i < n) :
    (mask k n).testBit ((k+1)*i+k) = true := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    rw [mask_succ, Nat.testBit_two_pow_mul_add _
      (show 2^k < (2 : ℕ)^(k+1) by exact pow_lt_pow_right₀ (by decide) (by omega))]
    cases i with
    | zero => simp
    | succ i =>
      rw [mul_add, mul_one, ite_eq_right (by omega),
        show (k+1)*i+(k+1)+k-(k+1) = (k+1)*i+k by omega]
      exact ih i (by omega)

def valid (k n : ℕ) (x : ℤ) : Bool :=
  decide (0 ≤ x) && decide (x.toNat < (2^(k+1))^n) &&
    ((x.toNat &&& mask k n) == 0)

def clear (k : ℕ) (x : ℤ) : Prop :=
  0 ≤ x ∧ ∀ i : ℕ, x.toNat.testBit ((k+1)*i+k) = false

theorem valid_clear {k n : ℕ} {x : ℤ} (h : valid k n x = true) : clear k x := by
  simp only [valid, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  refine ⟨h.1.1, fun i => ?_⟩
  by_cases hi : i < n
  · have H := congrArg (fun y : ℕ => y.testBit ((k+1)*i+k)) h.2
    simpa [Nat.testBit_and, mask_bit k n i hi] using H
  · refine Nat.testBit_lt_two_pow (h.1.2.trans_le ?_)
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by decide) ((Nat.mul_le_mul_left (k+1)
      (Nat.le_of_not_gt hi)).trans (Nat.le_add_right _ _))

theorem split_digit {k : ℕ} {x y c : ℤ} (hy : 0 ≤ y) (hc : 0 ≤ c)
    (hl : c < (2 : ℤ)^k) (he : x = (2 : ℤ)^k*y+c) :
    x.toNat = 2^k*y.toNat+c.toNat ∧ c.toNat < 2^k := by
  constructor
  · have hx : 0 ≤ x := he ▸ by positivity
    apply Int.ofNat_inj.mp
    push_cast
    rw [Int.toNat_of_nonneg hx, Int.toNat_of_nonneg hy, Int.toNat_of_nonneg hc]
    exact he
  · apply Int.ofNat_lt.mp
    push_cast
    rwa [Int.toNat_of_nonneg hc]

theorem clear_head {k : ℕ} {x y c : ℤ} (h : clear k x) (hb : |c| < (2 : ℤ)^k)
    (he : x = (2 : ℤ)^(k+1)*y+c) : 0 ≤ c ∧ clear k y := by
  have hp : (0 : ℤ) < 2^k := by positivity
  have hb' := abs_lt.mp hb
  have hy : 0 ≤ y := by
    by_contra! h'
    have h'' : y ≤ -1 := by omega
    rw [pow_succ] at he
    linarith [mul_le_mul_of_nonneg_left h'' hp.le, h.1]
  have hc : 0 ≤ c := by
    by_contra! hn
    have hy' : 0 ≤ y-1 := by
      by_contra! hm
      have hy0 : y = 0 := by omega
      rw [hy0, mul_zero, zero_add] at he
      linarith [h.1]
    have hc' : 0 ≤ (2 : ℤ)^k + c := by linarith
    have hl : (2 : ℤ)^k + c < 2^k := by linarith
    have hm : 0 ≤ (2 : ℤ)^k*1 + (2^k+c) := by linarith
    have hm' : (2 : ℤ)^k*1+(2^k+c) < 2^(k+1) := by rw [pow_succ]; linarith
    have H := h.2 0
    obtain ⟨h0,h1⟩ := split_digit hy' hm hm'
      (show x = (2 : ℤ)^(k+1)*(y-1)+(2^k*1+(2^k+c)) by rw [he, pow_succ]; ring)
    obtain ⟨h2,h3⟩ := split_digit zero_le_one hc' hl rfl
    rw [h0, mul_zero, zero_add, Nat.testBit_two_pow_mul_add _ h1,
      ite_eq_left (by omega), h2, Nat.testBit_two_pow_mul_add _ h3] at H
    simp at H
  refine ⟨hc, hy, fun i => ?_⟩
  have H := h.2 (i+1)
  obtain ⟨h0,h1⟩ := split_digit hy hc (hb'.2.trans (by rw [pow_succ]; linarith)) he
  rw [h0, Nat.testBit_two_pow_mul_add _ h1, mul_add, mul_one, ite_eq_right (by omega),
    show (k+1)*i+(k+1)+k-(k+1) = (k+1)*i+k by omega] at H
  exact H

theorem clear_coeff {k : ℕ} (p : Polynomial ℤ) (hb : ∀ i, |p.coeff i| < 2^k)
    (h : clear k (p.eval (2^(k+1)))) (i : ℕ) : 0 ≤ p.coeff i := by
  induction i generalizing p with
  | zero =>
    have he := congrArg (eval (2^(k+1))) (divX_mul_X_add p).symm
    rw [eval_add, eval_mul, eval_X, eval_C, mul_comm] at he
    exact (clear_head h (hb 0) he).1
  | succ i ih =>
    have he := congrArg (eval (2^(k+1))) (divX_mul_X_add p).symm
    rw [eval_add, eval_mul, eval_X, eval_C, mul_comm] at he
    rw [← coeff_divX]
    exact ih p.divX (fun i => by rw [coeff_divX]; exact hb (i+1)) (clear_head h (hb 0) he).2

theorem nonnegative {k n : ℕ} (p : Polynomial ℤ) (hb : ∀ i, |p.coeff i| < 2^k)
    (h : valid k n (p.eval (2^(k+1))) = true) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ (p.map (Int.castRingHom ℝ)).eval t := by
  rw [eval_eq_sum_range]
  refine sum_nonneg fun i _ => mul_nonneg ?_ (pow_nonneg ht _)
  rw [coeff_map, Int.coe_castRingHom]
  exact_mod_cast clear_coeff p hb (valid_clear h) i

end Susceptibility.Graph.Packed
