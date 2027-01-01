module

public import Susceptibility.Graph.RowFormula
public import Susceptibility.Graph.Numerical

/-!
Comparison between the Taylor coefficients of the truncated integral
and the polynomial already used for the sign tests.
-/

@[expose] public section
noncomputable section
open Finset Polynomial
namespace Susceptibility.Graph.Expansion
open Seeds Packed

theorem leaf_all {s : Tree} {a b : ℕ} (h : s.good a b = true) (n : ℕ) :
    (s.jet 0).coeff n = (leaf n s:ℝ) ∧ (n < a ∨ b ≤ n → leaf n s = 0) := by
  induction s generalizing a b with
  | term i c =>
    simp [Tree.good] at h
    obtain ⟨ha,hb⟩ := h
    subst a b
    by_cases hn : i = n
    · subst n
      simp [Tree.jet, leaf]
    · simp [Tree.jet, leaf, hn, Ne.symm hn]
  | node i j k l r ihl ihr =>
    simp [Tree.good] at h
    obtain ⟨⟨⟨ha,hb⟩,hl⟩,hr⟩ := h
    subst a b
    obtain ⟨hel,hzl⟩ := ihl hl
    obtain ⟨her,hzr⟩ := ihr hr
    change (l.jet 0 + r.jet 0).coeff n = ((if n < j then leaf n l else leaf n r:ℤ):ℝ) ∧
      (n < i ∨ k ≤ n → (if n < j then leaf n l else leaf n r) = 0)
    rw [coeff_add, hel, her]
    have hi := Tree.ordered hl
    have hk := Tree.ordered hr
    split
    · rw [hzr (by omega), Int.cast_zero, add_zero]
      exact ⟨rfl, fun _ => hzl (by omega)⟩
    · rw [hzl (by omega), Int.cast_zero, zero_add]
      exact ⟨rfl, fun _ => hzr (by omega)⟩

theorem coeff_eq (n : ℕ) :
    certifiedPolynomial.coeff n = (scale:ℝ)⁻¹ * leaf n rawData := by
  rw [certifiedPolynomial, Tree.candidate, coeff_C_mul, (leaf_all organized n).1, scale,
    Nat.cast_pow, Nat.cast_ofNat]

theorem amp_eq (n k : ℕ) (hk : 2*k ≤ n) :
    (amp n k:ℝ) = (fac n:ℝ) * factor n k := by
  have hd : (n-2*k).factorial*k.factorial ∣ n.factorial := by
    rw [mul_comm, show n-2*k = n-k-k by omega]
    exact (Nat.factorial_mul_factorial_dvd_factorial (show k ≤ n-k by omega)).trans
      (Nat.factorial_dvd_factorial (by omega))
  have he : (↑(n.factorial / ((n-2*k).factorial*k.factorial):ℕ):ℝ) *
      (((n-2*k).factorial:ℝ)*k.factorial) = n.factorial := by
    exact_mod_cast Nat.div_mul_cancel hd
  rw [amp, fac_eq, fac_eq, fac_eq, factor, ite_eq_left hk, ← mul_div_assoc]
  simp only [Int.cast_mul, Int.cast_natCast, Int.cast_pow, Int.cast_neg, Int.cast_ofNat,
    Nat.cast_pow, Nat.cast_ofNat]
  apply (eq_div_iff (by positivity)).mpr
  rw [mul_assoc, he, mul_comm]

def multiplier (n : ℕ) : ℝ := (fac n:ℝ) * (scale:ℝ)^2

theorem term_gap (n k : ℕ) (hn : n < 385) (hk : k ∈ range (n/2+1)) :
    |multiplier n * part n k 0 - (amp n k:ℝ) * first (2*(2*n-3*k))| ≤
      |(amp n k:ℝ)| * budgetT := by
  have hk' : 2*k ≤ n := by have := mem_range.mp hk; omega
  obtain ⟨hl,hu⟩ := first_error (2*n-3*k) (by omega)
  rw [part, zero_add, multiplier, mul_mul_mul_comm, ← amp_eq _ _ hk', ← mul_sub,
    abs_mul, abs_of_nonneg (sub_nonneg.mpr hl)]
  exact mul_le_mul_of_nonneg_left (sub_le_iff_le_add'.mpr hu) (abs_nonneg _)

theorem sum_gap (n : ℕ) (hn : n < 385) :
    |multiplier n * realCoefficient n - mainTerm n| ≤ (absTotal n:ℝ) * budgetT := by
  rw [formula, mul_sum, mainTerm, total_eq, Int.cast_sum, ← sum_sub_distrib,
    absTotal, total_eq, Int.cast_sum, Finset.sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k hk => ?_)
  rw [Int.cast_mul, Int.cast_natCast, Int.cast_abs]
  exact term_gap n k hn hk

theorem target_eq (n : ℕ) : (target n:ℝ) = multiplier n * certifiedPolynomial.coeff n := by
  have hs : (0:ℝ) < scale := by exact_mod_cast (show 0 < scale by decide +kernel)
  rw [target, coeff_eq, multiplier, pow_two]
  push_cast
  rw [← mul_assoc, ← mul_assoc, mul_assoc _ (scale:ℝ) (scale:ℝ)⁻¹,
    mul_inv_cancel₀ hs.ne', mul_one]

theorem numeric (n : ℕ) (hn : n < 385) :
    powerWeight n * (|(mainTerm n:ℝ) - target n| + (absTotal n:ℝ) * budgetT)
      ≤ (fac n:ℝ) * 2^2488 := by
  have H := through385 n (Nat.zero_le n) hn
  unfold passed at H
  have h := (Int.cast_le (R := ℝ)).mpr (of_decide_eq_true H)
  unfold powerWeight
  simp only [Int.cast_mul, Int.cast_add, Int.cast_sub, Int.cast_abs, Int.cast_natCast,
    Int.cast_pow, Int.cast_ofNat, Int.cast_max, Int.cast_one, Nat.cast_mul, Nat.cast_pow, Nat.cast_max, Nat.cast_one,
    Nat.cast_ofNat] at h
  exact h

theorem scale_eq (n : ℕ) :
    (fac n:ℝ) * 2^2488 = multiplier n * (1/2^152) := by
  rw [multiplier, scale, Nat.cast_pow, Nat.cast_ofNat, ← pow_mul, ← mul_div_assoc, mul_one]
  rw [eq_div_iff (by positivity), mul_assoc, ← pow_add]

theorem coefficient_error (n : ℕ) (hn : n < 385) :
    coefficientError n ≤ 1/2^152 := by
  have hp : 0 < multiplier n := by unfold multiplier; rw [fac_eq, scale]; positivity
  apply le_of_mul_le_mul_left _ hp
  rw [coefficientError, mul_left_comm, ← abs_of_pos hp, ← abs_mul, abs_of_pos hp,
      mul_sub, ← target_eq, ← scale_eq]
  refine le_trans (mul_le_mul_of_nonneg_left ?_
    (show 0 ≤ powerWeight n by unfold powerWeight; positivity)) (numeric n hn)
  rw [add_comm]
  exact (abs_sub_le _ (mainTerm n:ℝ) _).trans (add_le_add_left (sum_gap n hn) _)

theorem weighted_error : WeightedError := by
  unfold WeightedError
  refine (sum_le_card_nsmul (range 385) coefficientError (1/2^152)
    (fun n hn => coefficient_error n (mem_range.mp hn))).trans ?_
  rw [card_range, nsmul_eq_mul]
  norm_num

end Susceptibility.Graph.Expansion
