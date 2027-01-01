module

public import Susceptibility.Graph.Circle

/-!
Derivatives of the complex density. Its affine logarithmic derivative
gives a two-step recurrence for the real Taylor coefficients.
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
namespace Susceptibility.Graph

def scoreC (x : ℝ) (z : ℂ) := (↑(x^2/2 : ℝ) : ℂ) - x*z

theorem exponentC_slope (x : ℝ) (z : ℂ) :
    HasDerivAt (exponentC x) (scoreC x z) z := by
  have H := (((hasDerivAt_id' z).const_mul (↑(x^2/2 : ℝ))).const_add
    (-(↑(x^3/6 : ℝ) : ℂ))).fun_sub ((hasDerivAt_pow 2 z).const_mul (↑(x/2 : ℝ)))
  convert H using 1
  · rfl
  · unfold scoreC
    push_cast
    ring

theorem scoreC_slope (x : ℝ) (z : ℂ) : HasDerivAt (scoreC x) (-(x:ℂ)) z := by
  have H := ((hasDerivAt_id' z).const_mul (x:ℂ)).const_sub (↑(x^2/2 : ℝ))
  rw [mul_one] at H
  exact H

theorem entire_first (u : ℝ) :
    deriv (entireDensity u) = fun z => scoreC (spatial u) z * entireDensity u z := by
  funext z
  have H := ((exponentC_slope (spatial u) z).cexp.const_mul (cutoffSeries u : ℂ)).deriv
  unfold entireDensity
  rw [H]
  ring

theorem entire_jet (u : ℝ) (n : ℕ) :
    iteratedDeriv (n+2) (entireDensity u) = fun z =>
      scoreC (spatial u) z * iteratedDeriv (n+1) (entireDensity u) z -
      ((n:ℂ)+1)*(spatial u : ℂ) * iteratedDeriv n (entireDensity u) z := by
  have hd (j : ℕ) (z : ℂ) : HasDerivAt (iteratedDeriv j (entireDensity u))
      (iteratedDeriv (j+1) (entireDensity u) z) z := by
    rw [iteratedDeriv_succ]
    exact (density_entire_deriv _ _ _).hasDerivAt
  induction n with
  | zero =>
    funext z
    have H := ((scoreC_slope (spatial u) z).fun_mul (hd 0 z)).deriv
    rw [iteratedDeriv_zero] at H
    conv_lhs => rw [iteratedDeriv_succ, iteratedDeriv_one, entire_first, H]
    rw [iteratedDeriv_one, iteratedDeriv_zero]
    push_cast
    ring
  | succ n ih =>
    funext z
    have H := (((scoreC_slope (spatial u) z).fun_mul (hd (n+1) z)).fun_sub
      ((hd n z).const_mul (((n:ℂ)+1)*(spatial u : ℂ)))).deriv
    conv_lhs => rw [iteratedDeriv_succ, ih, H]
    push_cast
    ring

theorem exponentC_real (x z : ℝ) : exponentC x z = ↑(-kernel x z) := by
  unfold exponentC kernel
  push_cast
  ring

theorem entire_real (u z : ℝ) :
    entireDensity u z = ↑(cutoffSeries u * Real.exp (-kernel (spatial u) z)) := by
  rw [entireDensity, exponentC_real, Complex.ofReal_mul, Complex.ofReal_exp]

theorem scoreC_real (x z : ℝ) : scoreC x z = ↑(score z x) := by
  unfold scoreC score
  push_cast
  ring

theorem entire_real_jet {d : ℕ} (hd : d < 4) (u z : ℝ) :
    iteratedDeriv d (entireDensity u) (z : ℂ) = ↑(finiteDensity d z u) := by
  have h2 := congrFun (entire_jet u 0) (z:ℂ)
  have h3 := congrFun (entire_jet u 1) (z:ℂ)
  unfold finiteDensity
  interval_cases d
  · rw [iteratedDeriv_zero, entire_real]
    simp [multiplierD]
  · rw [iteratedDeriv_one, entire_first]
    simp only [scoreC_real, entire_real]
    simp [multiplierD, mul_assoc]
  · rw [h2, iteratedDeriv_zero, iteratedDeriv_one, entire_first]
    simp only [scoreC_real, entire_real]
    norm_num [multiplierD]
    ring
  · rw [h3, h2, iteratedDeriv_zero, iteratedDeriv_one, entire_first]
    simp only [scoreC_real, entire_real]
    norm_num [multiplierD]
    ring

def realJet (n : ℕ) (u : ℝ) := (iteratedDeriv n (entireDensity u) 0).re

theorem realJet_zero (u : ℝ) :
    realJet 0 u = cutoffSeries u * Real.exp (-(spatial u)^3/6) := by
  rw [realJet, iteratedDeriv_zero, ← Complex.ofReal_zero, entire_real]
  rw [Complex.ofReal_re]
  simp [kernel, neg_div]

theorem realJet_one (u : ℝ) : realJet 1 u = (spatial u)^2/2 * realJet 0 u := by
  rw [realJet, iteratedDeriv_one, entire_first, realJet, iteratedDeriv_zero]
  simp only [scoreC, mul_zero, sub_zero, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul]

theorem realJet_succ (n : ℕ) (u : ℝ) :
    realJet (n+2) u = (spatial u)^2/2 * realJet (n+1) u -
      ((n:ℝ)+1) * spatial u * realJet n u := by
  unfold realJet
  rw [entire_jet]
  simp only [scoreC, mul_zero, sub_zero, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, Complex.sub_re, Complex.add_re, Complex.add_im,
    Complex.natCast_re, Complex.natCast_im, Complex.one_re, Complex.one_im, add_zero]

theorem realJet_continuous (n : ℕ) : Continuous (realJet n) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 =>
      rw [funext realJet_zero]
      have hs : Continuous cutoffSeries := by
        unfold cutoffSeries
        exact continuous_finsetSum _ (fun k _ => continuous_const.mul
          ((continuous_const.mul (continuous_id.pow 3)).pow k))
      refine hs.mul ?_
      unfold spatial
      fun_prop
    | 1 =>
      rw [funext realJet_one]
      have h := ih 0 (by omega)
      unfold spatial
      fun_prop
    | j + 2 =>
      rw [funext (realJet_succ j)]
      have h1 := ih (j+1) (by omega)
      have h2 := ih j (by omega)
      unfold spatial
      fun_prop

theorem seriesTerm_real (d n : ℕ) (u z : ℝ) :
    (seriesTerm d u z n).re = (z^n/n.factorial) * realJet (n+d) u := by
  have he : (((n.factorial:ℂ)⁻¹) * (z:ℂ)^n) = ↑(z^n/n.factorial : ℝ) := by
    push_cast
    ring
  rw [seriesTerm, he, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  rfl

theorem real_jet_error {d : ℕ} (hd : d < 4) {u : ℝ} (hu : u ∈ Ioc (0:ℝ) 1)
    {z : ℝ} (hz : |z| ≤ 3) :
    |finiteDensity d z u - ∑ n ∈ Finset.range (385-d),
      (z^n/n.factorial) * realJet (n+d) u| ≤ 1 / 2^150 := by
  have H := seriesTerm_error hd hu (show ‖(z:ℂ)‖ ≤ 3 by simpa using hz)
  have h := (Complex.abs_re_le_norm _).trans H
  rw [Complex.sub_re, entire_real_jet hd, Complex.ofReal_re, Complex.re_sum] at h
  simp_rw [seriesTerm_real] at h
  exact h

end Susceptibility.Graph
