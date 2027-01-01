module

public import Susceptibility.Graph.Packed

/-!
Pack nonnegative coefficients into one natural number. Bounding the sum
of the coefficients below the base prevents all carries, including those
in products used for convolution.
-/

@[expose] public section
noncomputable section
open Polynomial Finset
namespace Susceptibility.Graph.Digits

def pack (f : ℕ → ℕ) (b d : ℕ) : ℕ → ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ)
    (fun s n => if n = 0 then 0 else f s)
    (fun _ rec s n => if n = 0 then 0 else if n = 1 then f s
      else rec s (n/2) + b^(n/2) * rec (s+n/2) (n-n/2)) d

theorem pack_eq (f : ℕ → ℕ) (b d s n : ℕ) (h : n ≤ 2^d) :
    pack f b d s n = ∑ i ∈ range n, f (s+i) * b^i := by
  induction d generalizing s n with
  | zero =>
    simp at h
    interval_cases n <;> simp [pack]
  | succ d ih =>
    change (if n = 0 then 0 else if n = 1 then f s
      else pack f b d s (n/2) + b^(n/2) * pack f b d (s+n/2) (n-n/2)) = _
    split
    · simp_all
    split
    · simp_all
    rw [pow_succ] at h
    rw [ih s _ (by omega), ih (s+n/2) _ (by omega)]
    have he := sum_range_add (fun i => f (s+i)*b^i) (n/2) (n-n/2)
    rw [show n/2+(n-n/2)=n by omega] at he
    rw [he, mul_sum]
    congr 1
    exact sum_congr rfl fun i _ => by rw [← add_assoc, pow_add]; ring

def poly (f : ℕ → ℕ) (n : ℕ) : ℕ[X] := ∑ i ∈ range n, monomial i (f i)

theorem coeff_poly (f : ℕ → ℕ) (n i : ℕ) :
    (poly f n).coeff i = if i < n then f i else 0 := by
  simp [poly, coeff_monomial, Finsupp.single_apply]

theorem eval_poly (f : ℕ → ℕ) (n b d : ℕ) (h : n ≤ 2^d) :
    (poly f n).eval b = pack f b d 0 n := by
  rw [poly, eval_finsetSum, pack_eq _ _ _ _ _ h]
  simp [eval_monomial]

theorem eval_step (p : ℕ[X]) (x : ℕ) : p.eval x = p.coeff 0 + x * p.divX.eval x := by
  conv => lhs; rw [← divX_mul_X_add p]
  rw [eval_add, eval_mul, eval_C, eval_X, add_comm, mul_comm]

theorem digit {b : ℕ} (p : ℕ[X]) (h : p.eval 1 < b) (n : ℕ) :
    p.eval b / b^n % b = p.coeff n := by
  induction n generalizing p with
  | zero =>
    rw [eval_step p 1, one_mul] at h
    rw [pow_zero, Nat.div_one, eval_step p b, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  | succ n ih =>
    rw [eval_step p 1, one_mul] at h
    rw [eval_step p b, pow_succ', ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ (by omega),
      Nat.div_eq_of_lt (show p.coeff 0 < b by omega), zero_add, ← coeff_divX]
    exact ih _ (by omega)

theorem digit_mod {b n k x : ℕ} (h : k < n) :
    x % b^n / b^k % b = x / b^k % b := by
  rw [← Nat.mod_mul_right_div_self, ← pow_succ,
    Nat.mod_mod_of_dvd _ (pow_dvd_pow _ (show k+1 ≤ n by omega)),
    pow_succ, Nat.mod_mul_right_div_self]

theorem same {b n : ℕ} (p q : ℕ[X]) (hp : p.eval 1 < b) (hq : q.eval 1 < b)
    (h : p.eval b % b^n = q.eval b % b^n) {i : ℕ} (hi : i < n) :
    p.coeff i = q.coeff i := by
  rw [← digit p hp, ← digit q hq, ← digit_mod hi, h, digit_mod hi]

end Susceptibility.Graph.Digits
