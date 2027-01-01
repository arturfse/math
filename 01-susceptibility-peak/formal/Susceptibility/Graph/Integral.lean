module

public import Susceptibility.Graph.Series
public import Mathlib.Analysis.Real.Pi.Bounds

/-!
A majorant for the excursion integrand on bounded parameter intervals,
including the origin of the integration variable as an improper endpoint.
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
namespace Susceptibility.Graph

def cutoff (M : ℝ) := 32 * (1 + M)
def allowance (M : ℝ) := M * (cutoff M)^2 / 2 + cutoff M

theorem exp_bound {x z M : ℝ} (hx : 0 < x) (hz : |z| ≤ M) :
    exponent (x ^ (3/2 : ℝ)) - kernel x z ≤ allowance M - x := by
  have hm := (abs_nonneg z).trans hz
  have hzm := (abs_le.mp hz).2
  have hs : (x ^ (3/2 : ℝ))^2 = x^3 := by
    rw [← Real.rpow_mul_natCast hx.le]
    norm_num
  have he : exponent (x ^ (3/2 : ℝ)) = 49 * x^3 / 384 := by
    unfold exponent
    rw [mul_pow, hs]
    ring
  rw [he]
  unfold kernel allowance
  have hz2 : 0 ≤ z^2*x := by positivity
  have hx3 : 0 ≤ x^3 := by positivity
  have hmx : z * x^2 ≤ M * x^2 := mul_le_mul_of_nonneg_right hzm (sq_nonneg _)
  have hc : 0 < cutoff M := by unfold cutoff; positivity
  by_cases h : x ≤ cutoff M
  · have hs' := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx.le h 2) hm
    linarith
  · have hx' : 32 + 32 * M ≤ x := by unfold cutoff at h; linarith
    have H := mul_le_mul_of_nonneg_right hx' (sq_nonneg x)
    have h1 : x ≤ x^2 := by nlinarith
    have h2 : 0 ≤ M * (cutoff M)^2 := by positivity
    linarith [show 0 ≤ M * x^2 by positivity]

theorem psi_exp_bound {t : ℝ} (ht : 0 ≤ t) :
    psi t ≤ (1 + t + t^2) * Real.exp (exponent t) := by
  have hc : Real.sqrt Real.pi / 2 ≤ 1 := by
    nlinarith [Real.pi_lt_four, Real.sq_sqrt Real.pi_pos.le]
  have h0 : multiplier t 0 ≤ t := by
    unfold multiplier
    rw [pow_zero, mul_one]
    exact mul_le_of_le_one_left ht hc
  have h1 : multiplier t 1 ≤ t^2 := by
    unfold multiplier
    rw [pow_one, sq]
    exact mul_le_mul (mul_le_of_le_one_left ht hc) (by linarith) (by positivity) ht
  have he : 1 ≤ Real.exp (exponent t) :=
    Real.one_le_exp_iff.mpr (by unfold exponent; positivity)
  have H := mul_le_mul_of_nonneg_right (add_le_add h0 h1) (Real.exp_pos (exponent t)).le
  exact (psi_upper ht).trans (by linarith)

theorem integrand_measurable (z : ℝ) : Measurable (integrand z) := by
  have hpsi : Measurable psi := by
    unfold psi
    exact Measurable.tsum fun _ => measurable_const.mul (measurable_id.pow_const _)
  have hk : Measurable (fun x => kernel x z) := by
    unfold kernel
    fun_prop
  exact (((measurable_id.pow_const _).mul
    (hpsi.comp (measurable_id.pow_const _))).mul hk.neg.exp).div_const _

def majorant (M x : ℝ) :=
  (Real.exp (allowance M) / Real.sqrt (2 * Real.pi)) *
    (Real.exp (-x) * x ^ (-(1/2 : ℝ)) + Real.exp (-x) * x ^ (1 : ℝ) +
    Real.exp (-x) * x ^ (5/2 : ℝ))

theorem majorant_integrable (M : ℝ) : IntegrableOn (majorant M) (Ioi 0) := by
  have h (s : ℝ) (hs : -1 < s) : IntegrableOn (fun x => Real.exp (-x) * x^s) (Ioi 0) := by
    simpa only [add_sub_cancel_right] using
      Real.GammaIntegral_convergent (show 0 < s + 1 by linarith)
  exact (((h _ (by norm_num : (-1 : ℝ) < -(1/2))).add (h 1 (by norm_num))).add
    (h (5/2) (by norm_num))).const_mul _

theorem integrand_bound {x z M : ℝ} (hx : 0 < x) (hz : |z| ≤ M) :
    ‖integrand z x‖ ≤ majorant M x := by
  let t := x ^ (3/2 : ℝ)
  have ht : 0 ≤ t := Real.rpow_nonneg hx.le _
  have hp : 0 ≤ psi t := tsum_nonneg fun _ => mul_nonneg (weight_pos _).le (pow_nonneg ht _)
  have hi : 0 ≤ integrand z x := by
    unfold integrand
    change 0 ≤ x ^ (-(1/2 : ℝ)) * psi t * Real.exp _ / _
    positivity
  have he : psi t * Real.exp (-kernel x z) ≤
      (1 + t + t^2) * (Real.exp (allowance M) * Real.exp (-x)) := by
    refine (mul_le_mul_of_nonneg_right (psi_exp_bound ht)
      (Real.exp_pos (-kernel x z)).le).trans ?_
    rw [mul_assoc, ← Real.exp_add, ← Real.exp_add]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (exp_bound hx hz)) (by positivity)
  have h1 : x ^ (-(1/2 : ℝ)) * t = x ^ (1 : ℝ) := by
    unfold t
    rw [← Real.rpow_add hx]
    norm_num
  have h2 : x ^ (-(1/2 : ℝ)) * t^2 = x ^ (5/2 : ℝ) := by
    unfold t
    rw [← Real.rpow_mul_natCast hx.le, ← Real.rpow_add hx]
    norm_num
  rw [Real.norm_eq_abs, abs_of_nonneg hi]
  unfold integrand majorant
  rw [mul_assoc, ← h1, ← h2]
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left he
    (Real.rpow_nonneg hx.le _)) (by positivity)).trans_eq ?_
  ring

theorem integrand_integrable (z : ℝ) : IntegrableOn (integrand z) (Ioi 0) := by
  refine Integrable.mono' (majorant_integrable |z|) (integrand_measurable z).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem (measurableSet_Ioi (a := (0 : ℝ)))] with x hx
  exact integrand_bound hx le_rfl

theorem convergence : Convergence :=
  ⟨fun _ ht => series_summable ht, integrand_integrable⟩

theorem profile_positive (z : ℝ) : 0 < profile z := profile_pos convergence z

end Susceptibility.Graph
