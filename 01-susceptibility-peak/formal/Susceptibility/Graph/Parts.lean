module

public import Susceptibility.Graph.PsiDerivative
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
Integration of the derivative of 8xh(x) over the positive half-line.
The same majorant as in the convergence proof controls both endpoints.
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
namespace Susceptibility.Graph

def boundary (r x : ℝ) := 8*x * integrand r x
def flux (r x : ℝ) :=
  28 * integrand r x + 12 * ((ppart-qpart) x * integrand r x) -
    3 * momentKernel 3 r x + 8*r * momentKernel 2 r x - 4*r^2 * momentKernel 1 r x

theorem rpow_slope {x : ℝ} (hx : 0 < x) (a : ℝ) :
    HasDerivAt (fun y : ℝ => y^a) (a*x^a/x) x := by
  convert Real.hasDerivAt_rpow_const (p := a) (Or.inl hx.ne') using 1
  rw [Real.rpow_sub hx, Real.rpow_one]
  ring

theorem psi_comp_slope {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun y : ℝ => psi (y^(3/2 : ℝ)))
      ((3/2)*(2+x^3/12+(ppart-qpart) x) * psi (x^(3/2 : ℝ))/x) x := by
  have H := psi_deriv (Real.rpow_pos_of_pos hx (3/2 : ℝ))
  have hd := H.differentiableAt.hasDerivAt
  convert hd.comp x (rpow_slope hx (3/2)) using 1
  · rfl
  rw [mul_assoc (3/2), ← signed_density hx]
  ring

theorem kernel_slope (r x : ℝ) :
    HasDerivAt (fun y => Real.exp (-kernel y r))
      (Real.exp (-kernel x r) * (-(x-r)^2/2)) x := by
  have H : HasDerivAt (fun y => -kernel y r) (-(x-r)^2/2) x := by
    have d := hasDerivAt_id' x
    convert (((d.pow 3).div_const 6 |>.sub
      (((d.pow 2).const_mul r).div_const 2)).add ((d.const_mul (r^2)).div_const 2)).neg using 1
    · rfl
    ring
  exact H.exp

theorem boundary_slope (r : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (boundary r) (flux r x) x := by
  have hd := (((rpow_slope hx (-(1/2))).fun_mul (psi_comp_slope hx)).fun_mul
    (kernel_slope r x)).div_const (Real.sqrt (2*Real.pi))
  convert ((hasDerivAt_id' x).const_mul 8).fun_mul hd using 1
  · rfl
  unfold flux momentKernel integrand
  field_simp
  ring

theorem signed_bounded : BoundedWeight (ppart-qpart) := by
  refine ⟨ppart_measurable.sub qpart_measurable, ?_⟩
  intro x hx
  have ht := Real.rpow_nonneg hx.le (3/2 : ℝ)
  have hp := zero_lt_one.trans_le (psi_ge_one convergence ht)
  have h0 : 0 ≤ ppart x := div_nonneg
    (tsum_nonneg fun k => mul_nonneg (residualCoefficient_nonneg k) (pow_nonneg ht _)) hp.le
  have hu : ppart x ≤ 1/2 := (div_le_iff₀ hp).mpr (p_small coefficient_bound ht)
  obtain ⟨h1,h2⟩ := qpart_bounds hx
  rw [Pi.sub_apply, abs_le]
  constructor <;> linarith

theorem flux_integral (r : ℝ) :
    IntegrableOn (flux r) (Ioi 0) ∧
    (∫ x in Ioi (0 : ℝ), flux r x) =
      28 * profile r + 12 * weighted (ppart-qpart) r -
      3 * moment 3 r + 8*r * moment 2 r - 4*r^2 * moment 1 r := by
  have h0 := (integrand_integrable r).const_mul 28
  have hw := (signed_bounded.integrable r).const_mul 12
  have h1 := (momentKernel_integrable 1 r).const_mul (4*r^2)
  have h2 := (momentKernel_integrable 2 r).const_mul (8*r)
  have h3 := (momentKernel_integrable 3 r).const_mul 3
  refine ⟨((((h0.add hw).sub h3).add h2).sub h1), ?_⟩
  unfold flux
  erw [integral_sub (((h0.add hw).sub h3).add h2) h1,
    integral_add ((h0.add hw).sub h3) h2, integral_sub (h0.add hw) h3, integral_add h0 hw,
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
    integral_const_mul]
  rfl

def boundaryBound (r x : ℝ) :=
  (8 * Real.exp (allowance |r|) / Real.sqrt (2*Real.pi)) *
    (x^(1/2 : ℝ) * Real.exp (-x) + x^(2 : ℝ) * Real.exp (-x) +
      x^(7/2 : ℝ) * Real.exp (-x))

theorem boundary_squeeze (r : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ boundary r x ∧ boundary r x ≤ boundaryBound r x := by
  rcases hx.eq_or_lt with h|h
  · subst x
    norm_num [boundary, boundaryBound, Real.zero_rpow]
  have h0 := integrand_pos convergence r h
  have H := integrand_bound h (le_refl |r|)
  rw [Real.norm_eq_abs, abs_of_pos h0] at H
  refine ⟨mul_nonneg (by positivity) h0.le,
    (mul_le_mul_of_nonneg_left H (by positivity : 0 ≤ 8*x)).trans_eq ?_⟩
  have he (s : ℝ) : x * x^s = x^(1+s) := by rw [Real.rpow_add h, Real.rpow_one]
  unfold majorant boundaryBound
  rw [show x^(1/2 : ℝ) = x * x^(-(1/2 : ℝ)) by rw [he]; norm_num,
      show x^(2 : ℝ) = x * x^(1 : ℝ) by rw [he]; norm_num,
      show x^(7/2 : ℝ) = x * x^(5/2 : ℝ) by rw [he]; norm_num]
  ring

theorem boundary_cont (r : ℝ) : ContinuousWithinAt (boundary r) (Ici 0) 0 := by
  have hc : Continuous (boundaryBound r) := by
    unfold boundaryBound
    fun_prop (disch := norm_num)
  have he : boundaryBound r 0 = 0 := by
    norm_num [boundaryBound, Real.zero_rpow]
  have H := hc.continuousWithinAt (s := Ici 0) (x := 0)
  rw [ContinuousWithinAt, he] at H
  rw [ContinuousWithinAt, show boundary r 0 = 0 by simp [boundary]]
  have hm : ∀ᶠ x in 𝓝[Ici (0:ℝ)] 0, 0 ≤ x := self_mem_nhdsWithin
  exact tendsto_const_nhds.squeeze' H
    (hm.mono fun _ hx => (boundary_squeeze r hx).1)
    (hm.mono fun _ hx => (boundary_squeeze r hx).2)

theorem boundary_infinity (r : ℝ) : Tendsto (boundary r) atTop (𝓝 0) := by
  have h (s : ℝ) : Tendsto (fun x : ℝ => x^s * Real.exp (-x)) atTop (𝓝 0) := by
    simpa using tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero s 1 zero_lt_one
  have H : Tendsto (boundaryBound r) atTop (𝓝 0) := by
    unfold boundaryBound
    simpa only [zero_add, mul_zero] using (((h (1/2)).add (h 2)).add (h (7/2))).const_mul
      (8*Real.exp (allowance |r|)/Real.sqrt (2*Real.pi))
  exact tendsto_const_nhds.squeeze' H
    ((eventually_ge_atTop (0 : ℝ)).mono fun _ hx => (boundary_squeeze r hx).1)
    ((eventually_ge_atTop (0 : ℝ)).mono fun _ hx => (boundary_squeeze r hx).2)

theorem integration_by_parts : IntegrationByParts := by
  intro r
  obtain ⟨hf,he⟩ := flux_integral r
  rw [← he, integral_Ioi_of_hasDerivAt_of_tendsto (boundary_cont r)
    (fun x hx => boundary_slope r hx) hf (boundary_infinity r)]
  simp [boundary]

end Susceptibility.Graph
