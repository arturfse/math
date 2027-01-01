module

public import Susceptibility.Graph.SpatialCut
public import Susceptibility.Graph.Magnitude

/-!
Truncate the excursion series on the unit interval and combine the
two analytic cutoffs with the remaining finite-interval estimate.
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
namespace Susceptibility.Graph

def finiteDensity (d : ℕ) (z u : ℝ) :=
  multiplierD d z (spatial u) * cutoffSeries u * Real.exp (-kernel (spatial u) z)

def truncated (d : ℕ) (z : ℝ) := ∫ u in Ioc (0:ℝ) 1, finiteDensity d z u

theorem finiteDensity_integrable (d : ℕ) (z : ℝ) :
    IntegrableOn (finiteDensity d z) (Ioc 0 1) := by
  have hs : Continuous cutoffSeries := by
    unfold cutoffSeries
    exact continuous_finsetSum _ (fun k _ => continuous_const.mul
      ((continuous_const.mul (continuous_id.pow 3)).pow k))
  have hm : Continuous (fun u => multiplierD d z (spatial u)) := by
    unfold multiplierD score spatial
    split_ifs <;> fun_prop
  have hc : Continuous (finiteDensity d z) := by
    refine (hm.mul hs).mul ?_
    unfold kernel spatial
    fun_prop
  exact hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self

theorem excursion_exponent {u : ℝ} (hu : u ∈ Ioc (0:ℝ) 1) (z : ℝ) :
    u^2703 * Real.exp (-kernel (spatial u) z) ≤ Real.exp (-170) := by
  have hu' := hu.1
  have hs := Real.log_le_sub_one_of_pos (pow_pos hu' 6)
  rw [Real.log_pow] at hs
  rw [← Real.exp_log (pow_pos hu' 2703), Real.log_pow, ← Real.exp_add, Real.exp_le_exp,
    kernel_difference]
  push_cast at hs ⊢
  linarith [Real.log_nonpos hu'.le hu.2, pow_nonneg hu'.le 6,
    mul_nonneg (sq_nonneg u) (sq_nonneg (16*u^2-2*z))]

theorem excursion_constant : (2:ℝ)^23 * 10^10 * Real.exp (-170) ≤ 1 / 2^180 := by
  have H := pow_le_pow_left₀ (by norm_num) exp_lower.le 170
  rw [← Real.exp_natCast_mul, Nat.cast_ofNat, mul_one] at H
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos _) (by positivity)]
  linarith

theorem excursion_point {u z : ℝ} (hu : u ∈ Ioc (0:ℝ) 1) (hz : |z| ≤ 3) (d : ℕ) :
    |density d z u - finiteDensity d z u| ≤ 1 / 2^180 := by
  have hm := spatial_multiplier hu.1.le le_rfl hu.2 hz d
  rw [one_pow, mul_one] at hm
  obtain ⟨hl,hh⟩ := cutoff_error hu.1.le hu.2
  unfold density finiteDensity
  rw [← sub_mul, ← mul_sub, abs_mul, abs_mul, abs_of_nonneg hl, abs_of_pos (Real.exp_pos _)]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul hm hh hl (by positivity))
    (Real.exp_pos _).le).trans ?_
  rw [← mul_assoc, mul_assoc (2^23*10^10)]
  exact (mul_le_mul_of_nonneg_left (excursion_exponent hu z) (by positivity)).trans
    excursion_constant

theorem unit_integral_bound {f : ℝ → ℝ} {C : ℝ} (h : ∀ u ∈ Ioc (0:ℝ) 1, |f u| ≤ C) :
    |∫ u in Ioc (0:ℝ) 1, f u| ≤ C := by
  have H := norm_setIntegral_le_of_norm_le_const
    (show volume (Ioc (0:ℝ) 1) < ⊤ by simp)
    (show ∀ u ∈ Ioc (0:ℝ) 1, ‖f u‖ ≤ C from fun u hu => by rw [Real.norm_eq_abs]; exact h u hu)
  simpa [Real.norm_eq_abs, Real.volume_real_Ioc] using H

theorem excursion_cutoff {d : ℕ} (hd : d < 4) {z : ℝ} (hz : |z| ≤ 3) :
    |(∫ u in Ioc (0:ℝ) 1, density d z u) - truncated d z| ≤ 1 / 2^180 := by
  have hi : IntegrableOn (density d z) (Ioc 0 1) :=
    (spatial_integral hd z).integrable.mono_set Ioc_subset_Ioi_self
  unfold truncated
  rw [← integral_sub hi (finiteDensity_integrable d z)]
  exact unit_integral_bound fun _ hu => excursion_point hu hz d

theorem truncation_error {d : ℕ} (hd : d < 4) {z : ℝ} (hz : |z| ≤ 3) :
    |phiD d z - truncated d z| ≤ 2 / 2^180 := by
  have ht := abs_sub_le (phiD d z) (∫ u in Ioc (0:ℝ) 1, density d z u) (truncated d z)
  linarith [spatial_cutoff hd hz, excursion_cutoff hd hz]

/-- Remaining approximation on [0,1] with a finite excursion polynomial. -/
def TruncatedError : Prop := ∀ d : ℕ, d < 4 → ∀ z ∈ Icc (-3 : ℝ) 3,
  |truncated d z - ((Polynomial.derivative^[d]) certifiedPolynomial).eval z| ≤
    1/2^150 + 1/2^140

theorem uniform_error (h : TruncatedError) : UniformError := by
  intro d hd z hz
  change |phiD d z - _| ≤ eta
  refine (abs_sub_le _ (truncated d z) _).trans
    ((add_le_add (truncation_error hd (abs_le.mpr hz)) (h d hd z hz)).trans ?_)
  norm_num [eta]

end Susceptibility.Graph
