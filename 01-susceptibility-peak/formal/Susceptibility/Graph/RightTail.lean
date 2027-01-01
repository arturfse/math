module

public import Susceptibility.Graph.Jensen

/-!
Right-tail inequalities for the profile. The third-moment identity
and the analytic decomposition of the signed remainder are kept separate.
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
namespace Susceptibility.Graph

theorem affine_variance (a z : ℝ) :
    0 ≤ moment 2 z - (2*a) * moment 1 z + a^2 * profile z := by
  let L := fun x => momentKernel 2 z x - (2*a) * momentKernel 1 z x + a^2 * integrand z x
  have hn : 0 ≤ ∫ x in Ioi (0 : ℝ), L x := by
    refine integral_nonneg_of_ae ?_
    filter_upwards [ae_restrict_mem (measurableSet_Ioi (a := (0 : ℝ)))] with x hx
    have H := mul_nonneg (sq_nonneg (x-a)) (integrand_pos convergence z hx).le
    unfold L momentKernel
    change 0 ≤ x^2 * integrand z x - (2*a) * (x^1 * integrand z x) + a^2 * integrand z x
    linarith
  have h1 := (momentKernel_integrable 1 z).const_mul (2*a)
  have h2 := momentKernel_integrable 2 z
  have h0 := (integrand_integrable z).const_mul (a^2)
  unfold L at hn
  erw [integral_add (h2.sub h1) h0, integral_sub h2 h1, integral_const_mul,
    integral_const_mul] at hn
  exact hn

theorem first_profile (z : ℝ) : deriv profile z = (1/2) * moment 2 z - z * moment 1 z := by
  rw [profile_eq_moment, moment_deriv]

theorem profile_deriv_positive (h : ThirdMoment) (z : ℝ) : 0 < deriv profile z := by
  have hp := profile_positive z
  have hm := moment_positive 1 z
  have hv := affine_variance (moment 1 z / profile z) z
  field_simp at hv
  rw [first_profile]
  apply lt_of_mul_lt_mul_left _ hp.le
  linarith [congrArg (fun x => x * moment 1 z) (h z)]

theorem profile_increasing (h : ThirdMoment) : StrictMono profile :=
  strictMono_of_deriv_pos (profile_deriv_positive h)

def polyQ (t : ℝ) := 2 + areaMean * t + t^2/12 + areaMean * t^3/192

theorem polyQ_nonnegative {t : ℝ} (ht : 0 ≤ t) : 0 ≤ polyQ t := by
  have h := area_mean_pos
  unfold polyQ
  positivity

theorem polyQ_le {t : ℝ} (ht : 0 ≤ t) : polyQ t ≤ 2 * psi t := by
  have h := (series_summable ht).sum_le_tsum (Finset.range 4)
    (fun j _ => mul_nonneg (weight_pos j).le (pow_nonneg ht j))
  change _ ≤ psi t at h
  norm_num [Finset.sum_range_succ, show weight 0 = 1 by simp [weight],
    weight_one, weight_two, weight_three] at h
  unfold polyQ
  linarith [mul_nonneg area_mean_pos.le ht, sq_nonneg t,
    mul_nonneg area_mean_pos.le (pow_nonneg ht 3)]

def qpart (x : ℝ) := polyQ (x ^ (3/2 : ℝ)) / psi (x ^ (3/2 : ℝ))

theorem qpart_measurable : Measurable qpart := by
  have hp : Measurable psi := by
    unfold psi
    exact Measurable.tsum fun _ => measurable_const.mul (measurable_id.pow_const _)
  have hq : Measurable polyQ := by unfold polyQ; fun_prop
  exact (hq.div hp).comp (measurable_id.pow_const _)

theorem qpart_bounds {x : ℝ} (hx : 0 < x) : 0 ≤ qpart x ∧ qpart x ≤ 2 := by
  have ht := Real.rpow_nonneg hx.le (3/2 : ℝ)
  have hp := zero_lt_one.trans_le (psi_ge_one convergence ht)
  exact ⟨div_nonneg (polyQ_nonnegative ht) hp.le, (div_le_iff₀ hp).mpr (polyQ_le ht)⟩

def score (r x : ℝ) := x^2/2 - r*x
def weighted (D : ℝ → ℝ) (r : ℝ) :=
  ∫ x in Ioi (0 : ℝ), D x * integrand r x

structure BoundedWeight (D : ℝ → ℝ) : Prop where
  meas : Measurable D
  bound : ∀ x : ℝ, 0 < x → |D x| ≤ 2

/-- Here P is the ratio of the positive remainder to Ψ at t = x^(3/2).
The last identity is the integration by parts formula before simplification
with the third-moment identity. -/
structure Remainder (P : ℝ → ℝ) : Prop where
  meas : Measurable P
  nonneg : ∀ x : ℝ, 0 < x → 0 ≤ P x
  small : ∀ x : ℝ, 0 < x → P x ≤ 1/2
  decay : ∀ x : ℝ, 0 < x → x^3 * P x ≤ 24
  parts : ∀ r : ℝ, 28 * profile r + 12 * weighted (P - qpart) r -
    3 * moment 3 r + 8 * r * moment 2 r - 4 * r^2 * moment 1 r = 0

variable {P D : ℝ → ℝ}

theorem Remainder.bounded (h : Remainder P) : BoundedWeight (P - qpart) := by
  refine ⟨h.meas.sub qpart_measurable, ?_⟩
  intro x hx
  obtain ⟨h1,h2⟩ := qpart_bounds hx
  rw [Pi.sub_apply, abs_le]
  constructor <;> linarith [h.nonneg x hx, h.small x hx]

theorem BoundedWeight.integrable (h : BoundedWeight D) (r : ℝ) :
    IntegrableOn (fun x => D x * integrand r x) (Ioi 0) := by
  refine Integrable.mono' ((integrand_integrable r).const_mul 2)
    (h.meas.mul (integrand_measurable r)).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem (measurableSet_Ioi (a := (0 : ℝ)))] with x hx
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (integrand_pos convergence r hx).le]
  exact mul_le_mul_of_nonneg_right (h.bound x hx) (integrand_pos convergence r hx).le

theorem score_eq (r x : ℝ) : momentSlope 0 r x = score r x * integrand r x := by
  unfold momentSlope score momentKernel
  ring

theorem BoundedWeight.derivative (h : BoundedWeight D) (z : ℝ) :
    IntegrableOn (fun x => D x * momentSlope 0 z x) (Ioi 0) ∧
    HasDerivAt (weighted D) (∫ x in Ioi (0 : ℝ), D x * momentSlope 0 z x) z := by
  let M := |z| + 1
  have hm : |z| < M := by dsimp [M]; linarith
  have hs : Icc (-M) M ∈ 𝓝 z := Icc_mem_nhds (abs_lt.mp hm).1 (abs_lt.mp hm).2
  have hmeas : Measurable (momentSlope 0 z) :=
    (measurable_const.mul (momentKernel_measurable 2 z)).sub
      (measurable_const.mul (momentKernel_measurable 1 z))
  have hi := (((gamma_majorant M 2).const_mul (1/2 : ℝ)).add
    ((gamma_majorant M 1).const_mul M)).const_mul 2
  refine hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun y x => D x * integrand y x) (F' := fun y x => D x * momentSlope 0 y x) hs
    (Eventually.of_forall fun y => (h.integrable y).aestronglyMeasurable)
    (h.integrable z) (h.meas.mul hmeas).aestronglyMeasurable ?_ hi ?_
  · filter_upwards [ae_restrict_mem (measurableSet_Ioi (a := (0 : ℝ)))] with x hx
    intro y hy
    rw [norm_mul, Real.norm_eq_abs]
    exact mul_le_mul (h.bound x hx) (momentSlope_bound 0 hx (abs_le.mpr hy))
      (norm_nonneg _) (by norm_num)
  · refine Eventually.of_forall fun x y _ => ?_
    simpa only [momentKernel, pow_zero, one_mul] using
      (momentKernel_derivative 0 y x).const_mul (D x)

theorem Remainder.leading (h : Remainder P) (ht : ThirdMoment) (r : ℝ) :
    r * growth profile r = 2 + (3/2) * (weighted (P - qpart) r / profile r) := by
  have H := third_derivative ht r
  rw [moment_deriv] at H
  norm_num at H
  have hf := profile_positive r
  unfold growth
  field_simp
  linear_combination -r * first_profile r - (3/2) * H - (1/4) * h.parts r

theorem Remainder.upper (h : Remainder P) (ht : ThirdMoment) (r : ℝ) :
    r * growth profile r ≤ 11/4 := by
  have H : weighted (P - qpart) r ≤ 1/2 * profile r := by
    unfold weighted profile
    rw [← integral_const_mul]
    refine integral_mono_ae (h.bounded.integrable r) ((integrand_integrable r).const_mul _) ?_
    filter_upwards [ae_restrict_mem (measurableSet_Ioi (a := (0 : ℝ)))] with x hx
    apply mul_le_mul_of_nonneg_right _ (integrand_pos convergence r hx).le
    rw [Pi.sub_apply]
    linarith [h.small x hx, (qpart_bounds hx).1]
  rw [h.leading ht]
  linarith [(div_le_iff₀ (profile_positive r)).mpr H]

theorem Remainder.identity (h : Remainder P) (ht : ThirdMoment) (r : ℝ) :
    r^2 * deriv (growth profile) r = -2 + (3/2) *
      ((r * deriv (weighted (P - qpart)) r -
        (1 + r * growth profile r) * weighted (P - qpart) r) / profile r) := by
  have hf : Differentiable ℝ profile := by rw [profile_eq_moment]; exact moment_diff _
  have hd : Differentiable ℝ (deriv profile) := by rw [profile_eq_moment]; exact moment_diff_two _
  have hp := profile_positive r
  have hg : Differentiable ℝ (growth profile) :=
    hd.div hf (fun x => (profile_positive x).ne')
  have hj := (h.bounded.derivative r).2.differentiableAt.hasDerivAt
  have H := ((hasDerivAt_id' r).fun_mul (hg r).hasDerivAt).deriv
  rw [show (fun x => x * growth profile x) = _ from funext (h.leading ht),
    (((hj.fun_div (hf r).hasDerivAt hp.ne').const_mul (3/2 : ℝ)).const_add 2).deriv] at H
  have hx := h.leading ht r
  unfold growth at *
  field_simp at H hx ⊢
  linear_combination -r * H - profile r * hx

def positiveBound (r x : ℝ) :=
  (3/(2*r)) * ((x-2*r)^2/3 + 3/4 + (x-2*r))

theorem Remainder.positive_point (h : Remainder P) (ht : ThirdMoment) {r x : ℝ} (hr : 0 < r) (hx : 0 < x) :
    (r * score r x - (1+r * growth profile r)) * P x ≤ positiveBound r x := by
  have hp := h.nonneg x hx
  have h0 : 0 < growth profile r := div_pos (profile_deriv_positive
    ht r) (profile_positive r)
  apply le_trans (b := r * score r x * P x)
  · exact mul_le_mul_of_nonneg_right (by nlinarith) hp
  unfold score positiveBound
  by_cases hv : x ≤ 2*r
  · have hs : x^2/2 - r*x ≤ 0 := by nlinarith
    have H := sq_nonneg (x-2*r+3/2)
    exact le_trans (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos
      hr.le hs) hp) (mul_nonneg (by positivity) (by linarith))
  · have hl : 4*r^2 ≤ x^2 := by nlinarith
    have h1 := mul_le_mul_of_nonneg_right hl (mul_nonneg hx.le hp)
    have h2 : r^2*x*P x ≤ 6 := by linarith [h.decay x hx]
    have h3 := mul_le_mul_of_nonneg_right h2 (show 0 ≤ x-2*r by linarith)
    apply le_of_mul_le_mul_left _ hr
    rw [← mul_assoc r (3/(2*r)), show r * (3/(2*r)) = 3/2 by field_simp]
    linarith [sq_nonneg (x-2*r-3/2)]

def positiveDensity (r x : ℝ) :=
  (3/(2*r)) * ((1/3)*momentKernel 2 r x + (1-4*r/3)*momentKernel 1 r x +
    (4*r^2/3 + 3/4 - 2*r) * integrand r x)

theorem positiveDensity_eq (r x : ℝ) :
    positiveDensity r x = positiveBound r x * integrand r x := by
  unfold positiveDensity positiveBound momentKernel
  ring

theorem positiveDensity_integrable (r : ℝ) : IntegrableOn (positiveDensity r) (Ioi 0) :=
  ((((momentKernel_integrable 2 r).const_mul (1/3 : ℝ)).add
    ((momentKernel_integrable 1 r).const_mul (1-4*r/3))).add
      ((integrand_integrable r).const_mul (4*r^2/3 + 3/4 - 2*r))).const_mul (3/(2*r))

theorem Remainder.positive_integral (h : Remainder P) (ht : ThirdMoment)
    {r : ℝ} (hr : 3 ≤ r) (hf : 24 < profile r) :
    (∫ x in Ioi (0 : ℝ), positiveDensity r x) < (3/4) * profile r := by
  have H1 := (momentKernel_integrable 2 r).const_mul (1/3 : ℝ)
  have H2 := (momentKernel_integrable 1 r).const_mul (1-4*r/3)
  have H3 := (integrand_integrable r).const_mul (4*r^2/3 + 3/4 - 2*r)
  unfold positiveDensity
  erw [integral_const_mul, integral_add (H1.add H2) H3, integral_add H1 H2]
  simp only [integral_const_mul]
  change 3/(2*r) * (1/3 * moment 2 r + (1-4*r/3)*moment 1 r +
    (4*r^2/3 + 3/4 - 2*r)*profile r) < _
  have hu := h.upper ht r
  have hp := profile_positive r
  have hr' : 0 < r := by linarith
  unfold growth at hu
  rw [← mul_div_assoc, div_le_iff₀ hp] at hu
  have hd : deriv profile r ≤ profile r := by
    apply le_of_mul_le_mul_left _ hr'
    nlinarith
  have h2 : (1/3 * moment 2 r + (1-4*r/3)*moment 1 r +
      (4*r^2/3 + 3/4 - 2*r)*profile r) < 3/2 * profile r := by
    have H := first_profile r
    rw [ht r] at H ⊢
    linarith
  refine (mul_lt_mul_of_pos_left h2 (by positivity : 0 < 3/(2*r))).trans_le ?_
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  nlinarith

def gaussianPart (r x : ℝ) :=
  (9/2 + 3*r^2*x/8) * Real.exp (-(r^2/8*x))

theorem gaussian_point {r x g : ℝ} (hx : 0 < x) (hg : r*g ≤ 11/4) :
    (1 + r*g - r * score r x) * Real.exp (-kernel x r) ≤ gaussianPart r x := by
  let s := x / 6 * (3*r/2 - x)^2
  let z := r^2*x
  let d := -r * score r x - z/4
  have hs : 0 ≤ s := by unfold s; positivity
  have hz : 0 ≤ z := by unfold z; positivity
  have hd : d^2 = (3/2)*z*s := by unfold d z s score; ring
  have h1 : (3/8)*z ≤ (z/8 + 3/4)^2 := by nlinarith [sq_nonneg (z/8-3/4)]
  have h2 : 4*s ≤ (1+s)^2 := by nlinarith [sq_nonneg (1-s)]
  have h3 : d ≤ (z/8 + 3/4)*(1+s) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, hd, show 3/2*z*s = 3/8*z*(4*s) by ring]
    exact mul_le_mul h1 h2 (by positivity) (sq_nonneg _)
  have he : 1 + r*g - r * score r x ≤ (9/2 + 3*r^2*x/8) * Real.exp s := by
    apply le_trans _ (mul_le_mul_of_nonneg_left (Real.add_one_le_exp s) (by positivity))
    have hzs := mul_nonneg hz hs
    unfold d z at *
    linarith
  refine (mul_le_mul_of_nonneg_right he (Real.exp_pos _).le).trans_eq ?_
  rw [mul_assoc, ← Real.exp_add, show s + -kernel x r = -(r^2/8*x) by unfold s kernel; ring]
  rfl

def gaussTerm (r a x : ℝ) :=
  (9/2 + 3*r^2*x/8) * GammaTerm (r/2) a x / (r/2)^5

def gaussianDensity (r x : ℝ) :=
  2 * gaussTerm r (1/2) x + areaMean * gaussTerm r 2 x +
    (1/12) * gaussTerm r (7/2) x + (areaMean/192) * gaussTerm r 5 x

theorem gauss_ratio (r a x : ℝ) (hx : 0 < x) :
    gaussTerm r (1/2+a) x = gaussTerm r (1/2) x * x^a := by
  unfold gaussTerm GammaTerm
  rw [show (1/2 : ℝ)+a-1 = 1/2-1+a by ring, Real.rpow_add hx]
  ring

theorem gaussianDensity_eq {r x : ℝ} (hr : 0 < r) (hx : 0 < x) :
    gaussianDensity r x = (x ^ (-(1/2 : ℝ)) * polyQ (x ^ (3/2 : ℝ)) /
      Real.sqrt (2*Real.pi)) * gaussianPart r x := by
  have H (k : ℕ) (u : ℝ) (hu : u = 1/2 + (3/2)*k) :
      gaussTerm r u x = gaussTerm r (1/2) x * (x ^ (3/2 : ℝ))^k := by
    rw [hu, gauss_ratio r _ _ hx, Real.rpow_mul_natCast hx.le]
  unfold gaussianDensity
  rw [H 1 2 (by norm_num), H 2 (7/2) (by norm_num), H 3 5 (by norm_num)]
  unfold gaussTerm GammaTerm polyQ gaussianPart
  rw [show (1/2 : ℝ)-1 = -(1/2) by ring, show (r/2)^2/2 = r^2/8 by ring]
  field_simp

def gaussValue (r a : ℝ) :=
  (9/2 + 3*a) * GammaValue (r/2) a / (r/2)^5

theorem gauss_expand (r a : ℝ) :
    EqOn (gaussTerm r a) (fun x =>
      (1 / (r/2)^5) * ((9/2) * GammaTerm (r/2) a x + (3*r^2/8) * GammaTerm (r/2) (a+1) x))
      (Ioi 0) := by
  intro x hx
  unfold gaussTerm GammaTerm
  simp only [show a+1-1 = (a-1)+1 by ring, Real.rpow_add_one (show 0 < x from hx).ne']
  ring

theorem gauss_integrable {r a : ℝ} (hr : 0 < r) (ha : 0 < a) :
    IntegrableOn (gaussTerm r a) (Ioi 0) := by
  have hr' : 0 < r/2 := by positivity
  have h1 := (gammaTerm_integrable hr' ha).const_mul (9/2 : ℝ)
  have h2 := (gammaTerm_integrable hr' (by positivity : 0 < a+1)).const_mul (3*r^2/8)
  exact (IntegrableOn.congr_fun ((h1.add h2).const_mul (1/(r/2)^5))
    (gauss_expand r a).symm measurableSet_Ioi)

theorem gauss_integral {r a : ℝ} (hr : 0 < r) (ha : 0 < a) :
    (∫ x in Ioi (0 : ℝ), gaussTerm r a x) = gaussValue r a := by
  have hr' : 0 < r/2 := by positivity
  have h1 := (gammaTerm_integrable hr' ha).const_mul (9/2 : ℝ)
  have h2 := (gammaTerm_integrable hr' (by positivity : 0 < a+1)).const_mul (3*r^2/8)
  rw [setIntegral_congr_fun measurableSet_Ioi (gauss_expand r a), integral_const_mul,
    integral_add h1 h2, integral_const_mul, integral_const_mul, gammaTerm_integral hr' ha,
    gammaTerm_integral hr' (by positivity), gamma_step hr' ha]
  unfold gaussValue
  field_simp
  ring

theorem gaussValue_eq {r : ℝ} (hr : 0 < r) (a : ℝ) :
    gaussValue r a =
      (9/2 + 3*a) / Real.sqrt (2*Real.pi) * ((8/r^2)^a * Real.Gamma a) := by
  unfold gaussValue GammaValue
  rw [show (1 : ℝ) / ((r/2)^2/2) = 8/r^2 by field_simp; norm_num]
  field_simp

theorem gauss_max {r a : ℝ} (hr : 3 ≤ r) (ha : 0 < a) :
    gaussValue r a ≤ gaussValue 3 a := by
  rw [gaussValue_eq (by linarith : 0 < r), gaussValue_eq (by norm_num : (0 : ℝ) < 3)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply mul_le_mul_of_nonneg_right _ (Real.Gamma_pos_of_pos ha).le
  exact Real.rpow_le_rpow (by positivity)
    (div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by nlinarith)) ha.le

theorem gauss_all :
    2 * gaussValue 3 (1/2) + areaMean * gaussValue 3 2 +
      (1/12) * gaussValue 3 (7/2) + (areaMean/192) * gaussValue 3 5 = 226544/19683 := by
  have H (r : ℝ) (hr : 0 < r) : areaMean * GammaValue r 2 = r := by
    unfold areaMean GammaValue
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    norm_num
    field_simp
    ring
  have hr : (0 : ℝ) < 3 / 2 := by norm_num
  have hg3 : GammaValue (3/2) (3/2) = (2 * (1/2) / (3/2)^2) * GammaValue (3/2) (1/2) := by
    convert gamma_step hr (by norm_num : (0 : ℝ) < 1/2) using 2
    norm_num
  unfold gaussValue
  rw [show (7/2 : ℝ) = 5/2+1 by norm_num, gamma_step hr (by norm_num),
    show (5/2 : ℝ) = 3/2+1 by norm_num, gamma_step hr (by norm_num),
    hg3, gamma_half hr]
  have h5 : areaMean * GammaValue (3/2) 5 = (2 * 4 / (3/2)^2) * (24/(3/2)^3) := by
    rw [show (5 : ℝ) = 4+1 by norm_num, gamma_step hr (by norm_num), ← gamma_four hr]
    ring
  linear_combination (112/81) * H _ hr + (13/972) * h5

theorem gaussianDensity_integrable {r : ℝ} (hr : 0 < r) :
    IntegrableOn (gaussianDensity r) (Ioi 0) :=
  ((((gauss_integrable hr (by norm_num : (0 : ℝ) < 1/2)).const_mul 2).add
    ((gauss_integrable hr (by norm_num : (0 : ℝ) < 2)).const_mul areaMean)).add
      ((gauss_integrable hr (by norm_num : (0 : ℝ) < 7/2)).const_mul (1/12 : ℝ))).add
        ((gauss_integrable hr (by norm_num : (0 : ℝ) < 5)).const_mul (areaMean/192))

theorem gaussianDensity_upper {r : ℝ} (hr : 3 ≤ r) :
    (∫ x in Ioi (0 : ℝ), gaussianDensity r x) < 12 := by
  have h : 0 < r := by linarith
  have h1 := (gauss_integrable h (by norm_num : (0 : ℝ) < 1/2)).const_mul 2
  have h2 := (gauss_integrable h (by norm_num : (0 : ℝ) < 2)).const_mul areaMean
  have h3 := (gauss_integrable h (by norm_num : (0 : ℝ) < 7/2)).const_mul (1/12 : ℝ)
  have h4 := (gauss_integrable h (by norm_num : (0 : ℝ) < 5)).const_mul (areaMean/192)
  unfold gaussianDensity
  erw [integral_add ((h1.add h2).add h3) h4, integral_add (h1.add h2) h3, integral_add h1 h2]
  simp only [integral_const_mul]
  rw [gauss_integral h (by norm_num : (0 : ℝ) < 1/2),
    gauss_integral h (by norm_num : (0 : ℝ) < 2),
    gauss_integral h (by norm_num : (0 : ℝ) < 7/2),
    gauss_integral h (by norm_num : (0 : ℝ) < 5)]
  have he := area_mean_pos.le
  linarith [gauss_max hr (by norm_num : (0 : ℝ) < 1/2),
    gauss_max hr (by norm_num : (0 : ℝ) < 7/2), gauss_all,
    mul_le_mul_of_nonneg_left (gauss_max hr (by norm_num : (0 : ℝ) < 2)) he,
    mul_le_mul_of_nonneg_left (gauss_max hr (by norm_num : (0 : ℝ) < 5)) he]

theorem qpart_point {r x g : ℝ} (hr : 0 < r) (hx : 0 < x) (hg : r*g ≤ 11/4) :
    (1 + r*g - r * score r x) * qpart x * integrand r x ≤ gaussianDensity r x := by
  let t := x ^ (3/2 : ℝ)
  have ht := Real.rpow_nonneg hx.le (3/2 : ℝ)
  have hψ := zero_lt_one.trans_le (psi_ge_one convergence ht)
  have hq := polyQ_nonnegative ht
  rw [gaussianDensity_eq hr hx]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (gaussian_point hx hg) (by positivity))
  unfold qpart integrand
  apply le_of_eq
  field_simp

theorem Remainder.comparison (h : Remainder P) (ht : ThirdMoment)
    {r x : ℝ} (hr : 0 < r) (hx : 0 < x) :
    r * ((P - qpart) x * momentSlope 0 r x) -
      (1+r * growth profile r) * ((P - qpart) x * integrand r x) ≤
      positiveDensity r x + gaussianDensity r x := by
  have H := mul_le_mul_of_nonneg_right (h.positive_point ht hr hx)
    (integrand_pos convergence r hx).le
  rw [score_eq, Pi.sub_apply, positiveDensity_eq]
  linarith [qpart_point hr hx (h.upper ht r)]

theorem positive_tail (h : Remainder P) (ht : ThirdMoment) (h3 : 24 < profile 3)
    (r : ℝ) (hr : 3 ≤ r) : r^2 * deriv (growth profile) r < -1/8 := by
  have hr' : 0 < r := by linarith
  have hf := h3.trans_le ((profile_increasing ht).monotone hr)
  obtain ⟨hi, hd⟩ := h.bounded.derivative r
  have h1 := hi.const_mul r
  have h2 := (h.bounded.integrable r).const_mul (1+r * growth profile r)
  have H := integral_mono_ae (h1.sub h2)
    ((positiveDensity_integrable r).add (gaussianDensity_integrable hr'))
    (by
      filter_upwards [ae_restrict_mem (measurableSet_Ioi (a := (0 : ℝ)))] with x hx
      exact h.comparison ht hr' hx)
  erw [integral_sub h1 h2, integral_add (positiveDensity_integrable r)
    (gaussianDensity_integrable hr'), integral_const_mul, integral_const_mul] at H
  rw [h.identity ht, hd.deriv]
  unfold weighted
  have hp := profile_positive r
  field_simp
  linarith [h.positive_integral ht hr hf, gaussianDensity_upper hr]

end Susceptibility.Graph
