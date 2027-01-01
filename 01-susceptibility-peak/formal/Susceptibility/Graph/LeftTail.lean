module

public import Susceptibility.Graph.Moment
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
The negative-tail calculation in §4. The integral is kept in the original
coordinate x. The factor r³ combines the squared score rescaling r² and
the extra normalization r used in the paper.
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
namespace Susceptibility.Graph

def ThirdMoment : Prop := ∀ z, moment 1 z = 2 + 2*z*profile z

def squareMoment (z : ℝ) :=
  moment 4 z / 4 - z * moment 3 z + z^2 * moment 2 z

theorem moment_positive (k : ℕ) (z : ℝ) : 0 < moment k z := by
  have hp (x : ℝ) (hx : 0 < x) : 0 < momentKernel k z x :=
    mul_pos (pow_pos hx _) (integrand_pos convergence z hx)
  have ha : 0 ≤ᵐ[volume.restrict (Ioi 0)] momentKernel k z := by
    filter_upwards [ae_restrict_mem (measurableSet_Ioi (a := (0 : ℝ)))] with x hx
    exact (hp x hx).le
  apply (setIntegral_pos_iff_support_of_nonneg_ae ha (momentKernel_integrable k z)).mpr
  have hm : 0 < volume (Ioi (0 : ℝ)) :=
    isOpen_Ioi.measure_pos volume ⟨1, zero_lt_one⟩
  exact hm.trans_le (measure_mono fun x hx => ⟨(hp x hx).ne', hx⟩)

theorem second_profile (z : ℝ) :
    deriv (deriv profile) z = squareMoment z - moment 1 z := by
  rw [profile_eq_moment, moment_deriv_two, moment_deriv, moment_deriv]
  unfold squareMoment
  norm_num
  ring

theorem variance (z : ℝ) :
    deriv (growth profile) z = squareMoment z / profile z - (growth profile z)^2 -
        moment 1 z / profile z := by
  have h := growth_deriv (f := profile) (by rw [profile_eq_moment]; exact moment_diff _)
    (by rw [profile_eq_moment]; exact moment_diff_two _) profile_positive
  rw [h]
  unfold numerator growth
  simp only [second_profile]
  have hp := (profile_positive z).ne'
  field_simp
  ring

theorem third_derivative (h : ThirdMoment) (z : ℝ) :
    deriv (moment 1) z = 2 * profile z + 2*z*deriv profile z := by
  have hd : Differentiable ℝ profile := by rw [profile_eq_moment]; exact moment_diff _
  have hx := ((((hasDerivAt_id' z).const_mul 2).fun_mul
    (hd z).hasDerivAt).const_add 2).deriv
  rw [mul_one] at hx
  rw [show moment 1 = fun y => 2 + 2*y*profile y from funext h]
  exact hx

theorem left_controls (h : ThirdMoment) {r : ℝ} (hr : 0 < r) :
    r * profile (-r) < 1 ∧ 0 < r * growth profile (-r) ∧ r * growth profile (-r) < 1 ∧
      r^2 * (moment 1 (-r) / profile (-r)) ≤ r * growth profile (-r) := by
  have hf := profile_positive (-r)
  have hm1 := moment_positive 1 (-r)
  have hm2 := moment_positive 2 (-r)
  have hm3 := moment_positive 3 (-r)
  have hd := third_derivative h (-r)
  rw [moment_deriv] at hd
  norm_num at hd
  have hd0 : deriv profile (-r) = (1/2) * moment 2 (-r) + r * moment 1 (-r) := by
    rw [profile_eq_moment, moment_deriv]
    ring
  unfold growth
  refine ⟨by linarith [h (-r)], mul_pos hr (div_pos (by nlinarith) hf), ?_, ?_⟩
  · rw [← mul_div_assoc, div_lt_iff₀ hf]
    linarith [mul_pos hr hm2]
  · rw [← mul_div_assoc, ← mul_div_assoc, div_le_div_iff_of_pos_right hf]
    nlinarith [mul_pos hr hm2]

def areaMean := Real.sqrt (2 * Real.pi) / 4

def GammaTerm (r a x : ℝ) :=
  (r^5 / Real.sqrt (2 * Real.pi)) * (x ^ (a - 1) * Real.exp (-(r^2/2 * x)))

def GammaValue (r a : ℝ) :=
  (r^5 / Real.sqrt (2 * Real.pi)) * ((1 / (r^2/2))^a * Real.Gamma a)

theorem gammaTerm_integrable {r a : ℝ} (hr : 0 < r) (ha : 0 < a) :
    IntegrableOn (GammaTerm r a) (Ioi 0) := by
  have H := integrableOn_rpow_mul_exp_neg_mul_rpow
    (by linarith : -1 < a-1) (show (0 : ℝ) < 1 by norm_num) (show 0 < r^2/2 by positivity)
  simp only [Real.rpow_one, neg_mul] at H
  exact H.const_mul _

theorem gammaTerm_integral {r a : ℝ} (hr : 0 < r) (ha : 0 < a) :
    (∫ x in Ioi (0 : ℝ), GammaTerm r a x) = GammaValue r a := by
  unfold GammaTerm GammaValue
  rw [integral_const_mul, Real.integral_rpow_mul_exp_neg_mul_Ioi ha (by positivity)]

theorem gamma_step {r a : ℝ} (hr : 0 < r) (ha : 0 < a) :
    GammaValue r (a+1) = (2*a/r^2) * GammaValue r a := by
  unfold GammaValue
  rw [Real.Gamma_add_one ha.ne', Real.rpow_add_one (by positivity)]
  field_simp

theorem gamma_half {r : ℝ} (hr : 0 < r) : GammaValue r (1/2) = r^4 := by
  unfold GammaValue
  rw [Real.Gamma_one_half_eq, ← Real.sqrt_eq_rpow, Real.sqrt_div (by norm_num),
    Real.sqrt_div (sq_nonneg _), Real.sqrt_sq hr.le, Real.sqrt_one,
    Real.sqrt_mul (by norm_num)]
  field_simp

theorem gamma_four {r : ℝ} (hr : 0 < r) :
    areaMean * GammaValue r 4 = 24 / r^3 := by
  have hg : Real.Gamma 4 = 6 := by
    norm_num
  unfold areaMean GammaValue
  rw [hg, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  field_simp
  ring

theorem log_minorant {u : ℝ} (hu : 0 ≤ u) : u - u^2/2 ≤ Real.log (1+u) := by
  let L := fun s : ℝ => Real.log (1+s) - (s - s^2/2)
  have hd (s : ℝ) (hs : 0 ≤ s) : HasDerivAt L (s^2/(1+s)) s := by
    have H := (((hasDerivAt_id' s).const_add (1 : ℝ)).log (by positivity)).fun_sub
      ((hasDerivAt_id' s).fun_sub (((hasDerivAt_id' s).fun_pow 2).div_const 2))
    unfold L
    convert H using 1
    norm_num
    field_simp
    ring
  have hm : MonotoneOn L (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici _) ?_ ?_ ?_
    · exact fun s hs => (hd s hs).continuousAt.continuousWithinAt
    · exact fun s hs => (hd s (interior_subset hs)).differentiableAt.differentiableWithinAt
    · intro s hs
      have hs' : 0 ≤ s := interior_subset hs
      rw [(hd s hs').deriv]
      positivity
  have H := hm (show (0 : ℝ) ∈ Ici 0 from le_rfl) hu hu
  simpa [L, sub_nonneg] using H

theorem exp_minorant {u : ℝ} (hu : 0 ≤ u) (v : ℝ) :
    1 + 2*u - u^2 + v ≤ (1+u)^2 * Real.exp v := by
  have h := Real.add_one_le_exp (Real.log (1+u) + Real.log (1+u) + v)
  rw [Real.exp_add, Real.exp_add, Real.exp_log (by positivity), ← sq] at h
  linarith [log_minorant hu]

def lowerDensity (r x : ℝ) :=
  GammaTerm r (5/2) x + (1/r) * GammaTerm r (7/2) x +
  areaMean * GammaTerm r 4 x -
  (1/(4*r^2) + r/2) * GammaTerm r (9/2) x - (1/6) * GammaTerm r (11/2) x

theorem lowerDensity_integrable {r : ℝ} (hr : 0 < r) :
    IntegrableOn (lowerDensity r) (Ioi 0) :=
  ((((gammaTerm_integrable hr (by norm_num : (0 : ℝ) < 5/2)).add
    ((gammaTerm_integrable hr (by norm_num : (0 : ℝ) < 7/2)).const_mul (1/r))).add
      ((gammaTerm_integrable hr (by norm_num : (0 : ℝ) < 4)).const_mul areaMean)).sub
        ((gammaTerm_integrable hr (by norm_num : (0 : ℝ) < 9/2)).const_mul
          (1/(4*r^2) + r/2))).sub
            ((gammaTerm_integrable hr (by norm_num : (0 : ℝ) < 11/2)).const_mul (1/6))

theorem lowerDensity_value {r : ℝ} (hr : 0 < r) :
    (∫ x in Ioi (0 : ℝ), lowerDensity r x) =
      3 * (1 - 9/2 * (1/r^3) - 245/4 * (1/r^3)^2) := by
  have H1 := gammaTerm_integrable hr (by norm_num : (0 : ℝ) < 5/2)
  have H2 := (gammaTerm_integrable hr (by norm_num : (0 : ℝ) < 7/2)).const_mul (1/r)
  have H3 := (gammaTerm_integrable hr (by norm_num : (0 : ℝ) < 4)).const_mul areaMean
  have H4 := (gammaTerm_integrable hr (by norm_num : (0 : ℝ) < 9/2)).const_mul (1/(4*r^2) + r/2)
  have H5 := (gammaTerm_integrable hr (by norm_num : (0 : ℝ) < 11/2)).const_mul (1/6)
  unfold lowerDensity
  erw [integral_sub (((H1.add H2).add H3).sub H4) H5, integral_sub ((H1.add H2).add H3) H4,
    integral_add (H1.add H2) H3, integral_add H1 H2]
  simp only [integral_const_mul]
  rw [gammaTerm_integral hr (by norm_num : (0 : ℝ) < 5/2),
    gammaTerm_integral hr (by norm_num : (0 : ℝ) < 7/2),
    gammaTerm_integral hr (by norm_num : (0 : ℝ) < 4),
    gammaTerm_integral hr (by norm_num : (0 : ℝ) < 9/2),
    gammaTerm_integral hr (by norm_num : (0 : ℝ) < 11/2), gamma_four hr]
  rw [show (11/2 : ℝ) = 9/2+1 by norm_num, gamma_step hr (by norm_num),
    show (9/2 : ℝ) = 7/2+1 by norm_num, gamma_step hr (by norm_num),
    show (7/2 : ℝ) = 5/2+1 by norm_num, gamma_step hr (by norm_num),
    show (5/2 : ℝ) = 3/2+1 by norm_num, gamma_step hr (by norm_num),
    show (3/2 : ℝ) = 1/2+1 by norm_num, gamma_step hr (by norm_num), gamma_half hr]
  field_simp
  ring

theorem lowerDensity_margin {r : ℝ} (hr : 3 ≤ r) :
    2185/972 ≤ ∫ x in Ioi (0 : ℝ), lowerDensity r x := by
  rw [lowerDensity_value (by linarith : 0 < r)]
  have h : 1 / r^3 ≤ (1/27 : ℝ) :=
    one_div_le_one_div_of_le (by norm_num)
      (by convert pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 3) hr 3 using 1; norm_num)
  have hr' : 0 < r := by linarith
  linarith [pow_le_pow_left₀ (by positivity) h 2]

theorem gammaRatio (r : ℝ) {x : ℝ} (hx : 0 < x) (t : ℝ) :
    GammaTerm r (5/2+t) x = GammaTerm r (5/2) x * x^t := by
  unfold GammaTerm
  rw [show (5/2 : ℝ)+t-1 = 5/2-1+t by ring, Real.rpow_add hx]
  ring

theorem lowerDensity_factored (r : ℝ) {x : ℝ} (hx : 0 < x) :
    lowerDensity r x = GammaTerm r (5/2) x *
      (1 + 2*(x/(2*r)) - (x/(2*r))^2 +
        (areaMean * x ^ (3/2 : ℝ) - r*x^2/2 - x^3/6)) := by
  have H (k : ℕ) (u : ℝ) (he : u = 5/2+k) :
      GammaTerm r u x = GammaTerm r (5/2) x * x^k := by
    rw [he, gammaRatio r hx, Real.rpow_natCast]
  unfold lowerDensity
  rw [H 1 (7/2) (by norm_num), H 2 (9/2) (by norm_num), H 3 (11/2) (by norm_num),
    show (4 : ℝ) = 5/2+3/2 by norm_num, gammaRatio r hx]
  ring

def squareDensity (r x : ℝ) :=
  r^3 * ((1/4) * momentKernel 4 (-r) x + r * momentKernel 3 (-r) x +
    r^2 * momentKernel 2 (-r) x)

theorem squareDensity_integrable (r : ℝ) : IntegrableOn (squareDensity r) (Ioi 0) :=
  ((((momentKernel_integrable 4 (-r)).const_mul (1/4 : ℝ)).add
    ((momentKernel_integrable 3 (-r)).const_mul r)).add
      ((momentKernel_integrable 2 (-r)).const_mul (r^2))).const_mul (r^3)

theorem squareDensity_value (r : ℝ) :
    (∫ x in Ioi (0 : ℝ), squareDensity r x) = r^3 * squareMoment (-r) := by
  have H1 := (momentKernel_integrable 4 (-r)).const_mul (1/4 : ℝ)
  have H2 := (momentKernel_integrable 3 (-r)).const_mul r
  have H3 := (momentKernel_integrable 2 (-r)).const_mul (r^2)
  unfold squareDensity squareMoment moment
  erw [integral_const_mul, integral_add (H1.add H2) H3, integral_add H1 H2]
  simp only [integral_const_mul]
  ring

theorem squareDensity_factored {r x : ℝ} (hr : 0 < r) (hx : 0 < x) :
    squareDensity r x = GammaTerm r (5/2) x * ((1 + x/(2*r))^2 *
      (psi (x ^ (3/2 : ℝ)) * Real.exp (-(r*x^2/2) - x^3/6))) := by
  have he : Real.exp (-kernel x (-r)) =
      Real.exp (-(r^2/2*x)) * Real.exp (-(r*x^2/2)-x^3/6) := by
    rw [← Real.exp_add]
    unfold kernel
    congr 1
    ring
  have hs : x ^ ((5/2 : ℝ)-1) = x ^ (-(1/2 : ℝ)) * x^2 := by
    rw [show (5/2 : ℝ)-1 = -(1/2)+(2 : ℕ) by norm_num, Real.rpow_add hx, Real.rpow_natCast]
  unfold squareDensity GammaTerm momentKernel integrand
  rw [he, hs]
  field_simp
  ring

def Jensen : Prop := ∀ t : ℝ, 0 ≤ t → Real.exp (areaMean * t) ≤ psi t

theorem density_comparison (h : Jensen) {r x : ℝ} (hr : 0 < r) (hx : 0 < x) :
    lowerDensity r x ≤ squareDensity r x := by
  rw [lowerDensity_factored r hx, squareDensity_factored hr hx]
  apply mul_le_mul_of_nonneg_left _ (by unfold GammaTerm; positivity)
  refine (exp_minorant (by positivity) _).trans ?_
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  rw [show areaMean * x ^ (3/2 : ℝ) - r*x^2/2 - x^3/6 =
    areaMean * x ^ (3/2 : ℝ) + (-(r*x^2/2) - x^3/6) by ring, Real.exp_add]
  exact mul_le_mul_of_nonneg_right (h _ (by positivity)) (Real.exp_pos _).le

theorem negative_tail (h : ThirdMoment) (hj : Jensen) (r : ℝ) (hr : 3 ≤ r) :
    241/972 < r^2 * deriv (growth profile) (-r) := by
  have hr' : 0 < r := by linarith
  have hsq : 2185/972 ≤ r^3 * squareMoment (-r) := by
    rw [← squareDensity_value]
    refine (lowerDensity_margin hr).trans (integral_mono_ae
      (lowerDensity_integrable hr') (squareDensity_integrable r) ?_)
    filter_upwards [ae_restrict_mem (measurableSet_Ioi (a := (0 : ℝ)))] with x hx
    exact density_comparison hj hr' hx
  obtain ⟨hf, hg, hg1, hm⟩ := left_controls h hr'
  have hg2 : (r * growth profile (-r))^2 < 1 := by nlinarith
  have hf0 := profile_positive (-r)
  have he : 2185/972 < r^2 * (squareMoment (-r) / profile (-r)) := by
    rw [← mul_div_assoc, lt_div_iff₀ hf0]
    apply lt_of_mul_lt_mul_left _ hr'.le
    linarith
  rw [variance]
  linarith

end Susceptibility.Graph
