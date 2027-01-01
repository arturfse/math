module

public import Susceptibility.Graph.Integral
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
Differentiation under the integral for the moments of the profile.
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
namespace Susceptibility.Graph

def momentKernel (k : ℕ) (z x : ℝ) := x^k * integrand z x
def moment (k : ℕ) (z : ℝ) := ∫ x in Ioi (0 : ℝ), momentKernel k z x
def momentSlope (k : ℕ) (z x : ℝ) :=
  (1/2) * momentKernel (k+2) z x - z * momentKernel (k+1) z x

theorem gamma_majorant (M : ℝ) (k : ℕ) :
    IntegrableOn (fun x => x^k * majorant M x) (Ioi 0) := by
  have H (s : ℝ) (hs : -1 < s) :
      IntegrableOn (fun x => x^k * (Real.exp (-x) * x^s)) (Ioi (0 : ℝ)) := by
    have hpos : 0 < (k : ℝ) + s + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    refine (Real.GammaIntegral_convergent hpos).congr_fun ?_ measurableSet_Ioi
    intro x hx
    dsimp
    rw [add_sub_cancel_right, Real.rpow_add (show 0 < x from hx), Real.rpow_natCast]
    ring
  have h := (((H _ (by norm_num : (-1 : ℝ) < -(1/2))).add (H 1 (by norm_num))).add
    (H (5/2) (by norm_num))).const_mul (Real.exp (allowance M) / Real.sqrt (2 * Real.pi))
  apply h.congr
  exact Eventually.of_forall fun x => by
    simp only [Pi.add_apply, majorant]
    ring

theorem momentKernel_measurable (k : ℕ) (z : ℝ) : Measurable (momentKernel k z) :=
  (measurable_id.pow_const k).mul (integrand_measurable z)

theorem momentKernel_bound (k : ℕ) {z x M : ℝ} (hx : 0 < x) (hz : |z| ≤ M) :
    ‖momentKernel k z x‖ ≤ x^k * majorant M x := by
  rw [momentKernel, norm_mul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hx.le _)]
  exact mul_le_mul_of_nonneg_left (integrand_bound hx hz) (pow_nonneg hx.le _)

theorem momentKernel_integrable (k : ℕ) (z : ℝ) :
    IntegrableOn (momentKernel k z) (Ioi 0) := by
  refine Integrable.mono' (gamma_majorant |z| k)
    (momentKernel_measurable k z).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem (measurableSet_Ioi (a := (0 : ℝ)))] with x hx
  exact momentKernel_bound k hx le_rfl

theorem momentKernel_derivative (k : ℕ) (z x : ℝ) :
    HasDerivAt (fun y => momentKernel k y x) (momentSlope k z x) z := by
  have ha := (((hasDerivAt_id' z).mul_const (x^2)).div_const (2 : ℝ)).const_sub (x^3 / 6)
  have hb := (((hasDerivAt_id' z).fun_pow 2).mul_const x).div_const 2
  have he := (ha.fun_add hb).neg.exp
  have h := ((he.const_mul (x ^ (-(1/2 : ℝ)) * psi (x ^ (3/2 : ℝ)))).div_const
    (Real.sqrt (2 * Real.pi))).const_mul (x^k)
  unfold momentSlope momentKernel integrand kernel
  convert h using 1
  norm_num
  ring

theorem momentSlope_bound (k : ℕ) {z x M : ℝ} (hx : 0 < x) (hz : |z| ≤ M) :
    ‖momentSlope k z x‖ ≤ (1/2) * (x^(k+2) * majorant M x) +
      M * (x^(k+1) * majorant M x) := by
  unfold momentSlope
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, norm_mul, Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1/2),
    Real.norm_eq_abs]
  exact add_le_add (mul_le_mul_of_nonneg_left (momentKernel_bound _ hx hz) (by norm_num))
    (mul_le_mul hz (momentKernel_bound _ hx hz) (norm_nonneg _) ((abs_nonneg _).trans hz))

theorem momentSlope_integral (k : ℕ) (z : ℝ) :
    (∫ x in Ioi (0 : ℝ), momentSlope k z x) =
      (1/2) * moment (k+2) z - z * moment (k+1) z := by
  unfold momentSlope moment
  rw [integral_sub ((momentKernel_integrable _ _).const_mul _)
    ((momentKernel_integrable _ _).const_mul _), integral_const_mul, integral_const_mul]

theorem moment_hasDerivAt (k : ℕ) (z : ℝ) :
    HasDerivAt (moment k) ((1/2) * moment (k+2) z - z * moment (k+1) z) z := by
  let M := |z| + 1
  have hm : |z| < M := by dsimp [M]; linarith
  have hs : Icc (-M) M ∈ 𝓝 z := Icc_mem_nhds (abs_lt.mp hm).1 (abs_lt.mp hm).2
  have hmeas : Measurable (momentSlope k z) :=
    (measurable_const.mul (momentKernel_measurable (k+2) z)).sub
      (measurable_const.mul (momentKernel_measurable (k+1) z))
  have hi := ((gamma_majorant M (k+2)).const_mul (1/2 : ℝ)).add
    ((gamma_majorant M (k+1)).const_mul M)
  rw [← momentSlope_integral]
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := momentKernel k) (F' := momentSlope k) hs
    (Eventually.of_forall fun y => (momentKernel_measurable k y).aestronglyMeasurable)
    (momentKernel_integrable k z) hmeas.aestronglyMeasurable ?_ hi
    (Eventually.of_forall fun x y _ => momentKernel_derivative k y x)).2
  filter_upwards [ae_restrict_mem (measurableSet_Ioi (a := (0 : ℝ)))] with x hx
  exact fun y hy => momentSlope_bound k hx (abs_le.mpr hy)

theorem moment_diff (k : ℕ) : Differentiable ℝ (moment k) :=
  fun z => (moment_hasDerivAt k z).differentiableAt

theorem moment_deriv (k : ℕ) :
    deriv (moment k) = fun z => (1/2) * moment (k+2) z - z * moment (k+1) z :=
  funext fun z => (moment_hasDerivAt k z).deriv

theorem moment_diff_two (k : ℕ) : Differentiable ℝ (deriv (moment k)) := by
  rw [moment_deriv]
  exact ((differentiable_const _).mul (moment_diff _)).sub
    (differentiable_id.mul (moment_diff _))

theorem moment_deriv_two (k : ℕ) :
    deriv (deriv (moment k)) = fun z =>
      (1/2) * deriv (moment (k+2)) z -
        (moment (k+1) z + z * deriv (moment (k+1)) z) := by
  rw [moment_deriv]
  funext z
  have h := (((moment_diff (k+2) z).hasDerivAt.const_mul (1/2 : ℝ)).fun_sub
    ((hasDerivAt_id' z).fun_mul (moment_diff (k+1) z).hasDerivAt)).deriv
  rw [one_mul] at h
  exact h

theorem moment_diff_three (k : ℕ) : Differentiable ℝ (deriv (deriv (moment k))) := by
  rw [moment_deriv_two]
  exact ((differentiable_const _).mul (moment_diff_two _)).sub
    ((moment_diff _).add (differentiable_id.mul (moment_diff_two _)))

theorem profile_eq_moment : profile = moment 0 := by
  funext z
  simp only [profile, moment, momentKernel, pow_zero, one_mul]

end Susceptibility.Graph
