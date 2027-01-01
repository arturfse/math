module

public import Susceptibility.Graph.Coefficients

/-!
The concrete polynomial in the integer certificate. Separating this
theorem from Approximation makes explicit which inequalities the kernel
has checked unconditionally.
-/

@[expose] public section
noncomputable section
open Set Polynomial
namespace Susceptibility.Graph
open Packed

def certifiedPolynomial := rawData.candidate

theorem checked_bounds : PolynomialBounds certifiedPolynomial := by
  have hm : margin < 1 / 100 := by norm_num [margin, size, tightL, tightU]
  have hr : (0 : ℝ) < r := by norm_num [r]
  have hl : (l : ℝ) / r = tightL := by norm_num [l, r, tightL]
  have hh : ((l+1 : ℤ) : ℝ) / r = tightU := by norm_num [l, r, tightU]
  unfold certifiedPolynomial
  constructor
  · intro x hx
    have H := interval_lower organized (by norm_num) (by norm_num) wide_left x
      (by norm_num; exact hx)
    norm_num [num_zero] at H ⊢
    exact H
  · intro x hx
    have H := interval_lower organized (by norm_num) (by norm_num) wide_slope x
      (by norm_num; exact hx)
    norm_num [num_one] at H ⊢
    exact H
  · intro x hx
    have H := interval_lower organized (by norm_num) (by norm_num) wide_right x
      (by norm_num; exact hx)
    norm_num [num_zero] at H ⊢
    exact H
  · have H := root_checked organized hr root_left
    simpa only [hl, Int.cast_one, one_mul, value] using H
  · have H := root_checked organized hr root_right
    rw [hh, Int.cast_neg, Int.cast_one, neg_one_mul] at H
    exact lt_neg.mp H
  · have H := value_checked organized (by norm_num) (by norm_num) at_three
    norm_num [Function.iterate_zero_apply] at H
    unfold value
    linarith [show eta < 1/100 by norm_num [eta]]
  · have H := value_checked organized (by norm_num) hr at_left
    rw [hl, Function.iterate_zero_apply] at H
    norm_num at H
    unfold value
    linarith
  · have H := value_checked organized (by norm_num) hr slope_min
    have G := value_checked organized (by norm_num) hr slope_max
    rw [hl, Function.iterate_one] at H G
    norm_num at H G
    unfold value
    constructor <;> linarith

theorem checked_compact (ha : Approximation certifiedPolynomial) :
    CompactTests (value certifiedPolynomial) :=
  checked_bounds.compact ha

end Susceptibility.Graph
