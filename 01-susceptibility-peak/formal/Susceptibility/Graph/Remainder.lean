module

public import Susceptibility.Graph.RightTail

/-!
The power series P in §3, indexed from order four.
-/

@[expose] public section
noncomputable section
namespace Susceptibility.Graph

def residualCoefficient (k : ℕ) :=
  ((k : ℝ)+2) * weight (k+4) - weight (k+2)/12

def seriesP (t : ℝ) :=
  ∑' k : ℕ, residualCoefficient k * t^(k+4)

def ppart (x : ℝ) := seriesP (x ^ (3/2 : ℝ)) / psi (x ^ (3/2 : ℝ))

def CoefficientBound : Prop := ∀ k : ℕ,
  residualCoefficient k ≤ 2 / ((k : ℝ)+4) * weight (k+4)

def IntegrationByParts : Prop := ∀ r : ℝ,
  28 * profile r + 12 * weighted (ppart - qpart) r -
    3 * moment 3 r + 8*r * moment 2 r - 4*r^2 * moment 1 r = 0

theorem residualCoefficient_nonneg (k : ℕ) : 0 ≤ residualCoefficient k := by
  have H := weight_two_step (show 2 ≤ k+2 by omega)
  push_cast at H
  unfold residualCoefficient
  linarith

theorem ppart_measurable : Measurable ppart := by
  have hp : Measurable psi := by
    unfold psi
    exact Measurable.tsum fun _ => measurable_const.mul (measurable_id.pow_const _)
  have hP : Measurable seriesP := by
    unfold seriesP
    exact Measurable.tsum fun _ => measurable_const.mul (measurable_id.pow_const _)
  exact (hP.div hp).comp (measurable_id.pow_const _)

theorem shifted_sum {t : ℝ} (ht : 0 ≤ t) (j : ℕ) :
    (∑' k : ℕ, weight (k+j) * t^(k+j)) ≤ psi t := by
  have h := (series_summable ht).sum_add_tsum_nat_add j
  have hp : 0 ≤ ∑ k ∈ Finset.range j, weight k * t^k :=
    Finset.sum_nonneg fun k _ => mul_nonneg (weight_pos k).le (pow_nonneg ht k)
  unfold psi
  linarith

theorem coeff_half (h : CoefficientBound) (k : ℕ) :
    residualCoefficient k ≤ (1/2) * weight (k+4) := by
  refine (h k).trans (mul_le_mul_of_nonneg_right ?_ (weight_pos _).le)
  rw [div_le_iff₀ (by positivity)]
  linarith [Nat.cast_nonneg (α := ℝ) k]

theorem coeff_shift (h : CoefficientBound) (k : ℕ) :
    residualCoefficient k ≤ 24 * weight (k+6) := by
  have H := weight_two_step (show 2 ≤ k+4 by omega)
  push_cast at H
  refine (h k).trans ?_
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  linarith

theorem p_summable (h : CoefficientBound) {t : ℝ} (ht : 0 ≤ t) :
    Summable fun k : ℕ => residualCoefficient k * t^(k+4) := by
  have H := (summable_nat_add_iff 4).mpr (series_summable ht)
  refine Summable.of_nonneg_of_le
    (fun k => mul_nonneg (residualCoefficient_nonneg k) (pow_nonneg ht _))
    (fun k => ?_) (H.mul_left (1/2 : ℝ))
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (coeff_half h _) (pow_nonneg ht _)

theorem p_small (h : CoefficientBound) {t : ℝ} (ht : 0 ≤ t) :
    seriesP t ≤ (1/2) * psi t := by
  have H := (summable_nat_add_iff 4).mpr (series_summable ht)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (shifted_sum ht 4) (by norm_num))
  rw [← tsum_mul_left]
  refine (p_summable h ht).tsum_le_tsum (fun k => ?_) (H.mul_left (1/2 : ℝ))
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (coeff_half h _) (pow_nonneg ht _)

theorem p_decay (h : CoefficientBound) {t : ℝ} (ht : 0 ≤ t) :
    t^2 * seriesP t ≤ 24 * psi t := by
  have H := (summable_nat_add_iff 6).mpr (series_summable ht)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (shifted_sum ht 6) (by norm_num))
  unfold seriesP
  rw [← tsum_mul_left, ← tsum_mul_left]
  refine ((p_summable h ht).mul_left (t^2)).tsum_le_tsum (fun k => ?_) (H.mul_left 24)
  rw [mul_left_comm, ← pow_add, show 2 + (k+4) = k+6 by omega, ← mul_assoc 24]
  exact mul_le_mul_of_nonneg_right (coeff_shift h _) (pow_nonneg ht _)

theorem remainder_from_inputs (hc : CoefficientBound) (hi : IntegrationByParts) :
    Remainder ppart := by
  refine ⟨ppart_measurable, ?_, ?_, ?_, hi⟩ <;> intro x hx <;>
    have ht := Real.rpow_nonneg hx.le (3/2 : ℝ) <;>
    have hp := zero_lt_one.trans_le (psi_ge_one convergence ht)
  · exact div_nonneg (tsum_nonneg fun k =>
      mul_nonneg (residualCoefficient_nonneg k) (pow_nonneg ht _)) hp.le
  · exact (div_le_iff₀ hp).mpr (p_small hc ht)
  · unfold ppart
    rw [← mul_div_assoc, div_le_iff₀ hp]
    have H := p_decay hc ht
    rw [← Real.rpow_mul_natCast hx.le] at H
    norm_num at H
    exact H

end Susceptibility.Graph
