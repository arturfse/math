module

public import Susceptibility.Graph.Companion

/-!
The derivative of the companion integral, expressed using the profile
and its first moment. The proof differentiates in z and integrates by
parts in x.
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
namespace Susceptibility.Graph.Volterra

def density (z x : ℝ) := rate z x * U z x
def D (z x : ℝ) := (z-x + rate z x * score z x) * U z x
def V (z : ℝ) := ∫ x in Ioi (0:ℝ), density z x
def difference (z : ℝ) := V z - z
def bridge (z x : ℝ) := score z x * U z x
def bound (M x : ℝ) := 4 * (M+x)^4 * majorant M x

theorem powers {F : ℝ → ℝ} (h : ∀ n : ℕ, IntegrableOn (fun x => x^n * F x) (Ioi 0))
    (M : ℝ) (d n : ℕ) :
    IntegrableOn (fun x => (M+x)^d * (x^n * F x)) (Ioi 0) := by
  induction d generalizing n with
  | zero => simpa only [pow_zero, one_mul] using h n
  | succ d ih =>
    refine IntegrableOn.congr_fun (((ih n).const_mul M).add (ih (n+1))) ?_ measurableSet_Ioi
    intro x _
    simp only [Pi.add_apply, pow_succ]
    ring

theorem bound_integrable (M : ℝ) : IntegrableOn (bound M) (Ioi 0) := by
  unfold bound IntegrableOn
  simpa only [pow_zero, one_mul, ← mul_assoc] using
    (powers (gamma_majorant M) M 4 0).const_mul (4:ℝ)

theorem density_deriv (z x : ℝ) : HasDerivAt (fun y => density y x) (D z x) z := by
  have ha := (((hasDerivAt_id' z).mul_const (x^2)).div_const (2 : ℝ)).const_sub (x^3 / 6)
  have hb := (((hasDerivAt_id' z).fun_pow 2).mul_const x).div_const 2
  have he := (ha.fun_add hb).neg.exp
  have h := ((((hasDerivAt_id' z).const_sub x).fun_pow 2).div_const 2).fun_mul
    (he.const_mul (C x))
  unfold density D U E kernel rate score
  convert h using 1
  norm_num
  ring

theorem local_bound {M x z : ℝ} (hm : 1 ≤ M) (hx : 0 < x) (hz : |z| ≤ M) :
    ‖density z x‖ ≤ bound M x ∧ ‖D z x‖ ≤ bound M x := by
  have hm' : 0 < M := by linarith
  have h1 : 1 ≤ M+x := by linarith
  have hs : |score z x| ≤ (M+x)^2 := by
    unfold score
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_of_pos hx, abs_of_nonneg (by positivity : 0 ≤ x^2/2)]
    nlinarith [mul_le_mul_of_nonneg_right hz hx.le]
  have hr : |rate z x| ≤ (M+x)^2 := by
    rw [rate, abs_of_nonneg (by positivity)]
    have hh := abs_sub x z
    rw [abs_of_pos hx] at hh
    nlinarith [sq_abs (x-z), abs_nonneg (x-z)]
  have he : |z-x| ≤ M+x :=
    (abs_sub z x).trans (add_le_add hz (abs_of_pos hx).le)
  have hi := integrand_bound hx hz
  rw [Real.norm_eq_abs, abs_of_pos (integrand_pos convergence z hx)] at hi
  have hb : ∀ a : ℝ, |a| ≤ 2*(M+x)^4 → ‖a * U z x‖ ≤ bound M x := by
    intro a ha
    rw [Real.norm_eq_abs, abs_mul]
    exact (mul_le_mul ha ((U_bound z hx).trans (mul_le_mul_of_nonneg_left hi (by norm_num)))
      (abs_nonneg _) (by positivity)).trans_eq (by unfold bound; ring)
  constructor
  · apply hb
    linarith [pow_le_pow_right₀ h1 (show 2 ≤ 4 by decide), pow_nonneg (show 0 ≤ M+x by positivity) 4]
  · apply hb
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul]
    have h := mul_le_mul hr hs (abs_nonneg _) (by positivity)
    linarith [show M+x ≤ (M+x)^4 from le_self_pow₀ h1 (by decide : 4 ≠ 0),
      show (M+x)^2 * (M+x)^2 = (M+x)^4 by ring]

theorem density_meas (z : ℝ) : Measurable (density z) :=
  (show Measurable (rate z) by unfold rate; fun_prop).mul (U_meas z)

theorem density_integrable (z : ℝ) : IntegrableOn (density z) (Ioi 0) := by
  refine Integrable.mono' (bound_integrable (|z|+1))
    (density_meas z).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem (measurableSet_Ioi (a := (0:ℝ)))] with x hx
  exact (local_bound (by linarith [abs_nonneg z]) hx (by linarith)).1

theorem V_deriv (z : ℝ) :
    IntegrableOn (D z) (Ioi 0) ∧ HasDerivAt V (∫ x in Ioi (0:ℝ), D z x) z := by
  let M := |z| + 1
  have hm : |z| < M := by unfold M; linarith
  have hs : Icc (-M) M ∈ 𝓝 z := Icc_mem_nhds (abs_lt.mp hm).1 (abs_lt.mp hm).2
  have hd : Measurable (D z) := (show Measurable (fun x => z-x + rate z x * score z x)
    by unfold rate score; fun_prop).mul (U_meas z)
  refine hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := density) (F' := D) hs
    (Eventually.of_forall fun y => (density_meas y).aestronglyMeasurable)
    (density_integrable z) hd.aestronglyMeasurable ?_ (bound_integrable M)
    (Eventually.of_forall fun x y _ => density_deriv y x)
  filter_upwards [ae_restrict_mem (measurableSet_Ioi (a := (0:ℝ)))] with x hx
  exact fun y hy => (local_bound (by unfold M; linarith [abs_nonneg z]) hx (abs_le.mpr hy)).2

theorem bridge_deriv (z : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (bridge z) ((x/2-z)*integrand z x - D z x) x := by
  have hd : HasDerivAt (score z) (x-z) x := by
    convert ((hasDerivAt_pow 2 x).div_const 2).fun_sub ((hasDerivAt_id' x).const_mul z) using 1
    · rfl
    norm_num
  convert hd.fun_mul ((C_deriv hx).fun_mul (kernel_slope z x)) using 1
  · rfl
  rw [← H_E]
  unfold D U rate score E
  field_simp
  ring

theorem bridge_bound (z : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    |bridge z x| ≤ |x/2-z|/4 * boundary z x := by
  rcases hx.eq_or_lt with h|h
  · subst x
    simp [bridge, score, boundary]
  rw [bridge, show score z x = (x/2-z)*x by unfold score; ring,
    abs_mul, abs_mul, abs_of_pos h]
  exact (mul_le_mul_of_nonneg_left (U_bound z h) (by positivity)).trans_eq
    (by unfold boundary; ring)

theorem bridge_cont (z : ℝ) : ContinuousWithinAt (bridge z) (Ici 0) 0 := by
  have hc : Continuous (fun x : ℝ => |x/2-z|/4) := by fun_prop
  have ht := (hc.continuousWithinAt (s := Ici 0) (x := 0)).mul (boundary_cont z)
  rw [ContinuousWithinAt, Pi.mul_apply, show (boundary z 0) = 0 by simp [boundary], mul_zero] at ht
  rw [ContinuousWithinAt, show bridge z 0 = 0 by simp [bridge, score]]
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  simp only [Real.norm_eq_abs]
  have hm : ∀ᶠ x in 𝓝[Ici (0:ℝ)] 0, 0 ≤ x := self_mem_nhdsWithin
  exact tendsto_const_nhds.squeeze' ht (Eventually.of_forall fun _ => abs_nonneg _)
    (hm.mono fun _ hx => bridge_bound z hx)

theorem x_boundary_infinity (z : ℝ) :
    Tendsto (fun x => x * boundary z x) atTop (𝓝 0) := by
  have h (s : ℝ) : Tendsto (fun x : ℝ => x*(x^s * Real.exp (-x))) atTop (𝓝 0) := by
    refine (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (s+1) 1 zero_lt_one).congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
    simp only [Real.rpow_add_one hx.ne', neg_one_mul]
    ring
  have H : Tendsto (fun x => x * boundaryBound z x) atTop (𝓝 0) := by
    simpa only [zero_add, mul_zero] using
      ((((h (1/2)).add (h 2)).add (h (7/2))).const_mul
        (8*Real.exp (allowance |z|)/Real.sqrt (2*Real.pi))).congr'
      (Eventually.of_forall (fun x => by unfold boundaryBound; ring))
  exact tendsto_const_nhds.squeeze' H
    ((eventually_ge_atTop (0:ℝ)).mono fun x hx => mul_nonneg hx (boundary_squeeze z hx).1)
    ((eventually_ge_atTop (0:ℝ)).mono fun x hx =>
      mul_le_mul_of_nonneg_left (boundary_squeeze z hx).2 hx)

theorem bridge_infinity (z : ℝ) : Tendsto (bridge z) atTop (𝓝 0) := by
  have H := (((x_boundary_infinity z).div_const 2).sub
    ((boundary_infinity z).const_mul z)).abs.div_const 4
  simp only [zero_div, mul_zero, sub_zero, abs_zero] at H
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  simp only [Real.norm_eq_abs]
  refine tendsto_const_nhds.squeeze' H (Eventually.of_forall fun _ => abs_nonneg _) ?_
  filter_upwards [eventually_ge_atTop (0:ℝ)] with x hx
  refine (bridge_bound z hx).trans_eq ?_
  rw [show x * boundary z x / 2 - z * boundary z x =
        (x/2-z)*boundary z x by ring,
      abs_mul, abs_of_nonneg (boundary_squeeze z hx).1]
  ring

theorem difference_slope (z : ℝ) : HasDerivAt difference (defect z) z := by
  have h1 := (momentKernel_integrable 1 z).const_mul (1/2:ℝ)
  have h0 := (integrand_integrable z).const_mul z
  have hi : IntegrableOn (fun x => (x/2-z)*integrand z x) (Ioi 0) := by
    refine IntegrableOn.congr_fun (h1.sub h0) ?_ measurableSet_Ioi
    intro x _
    simp only [Pi.sub_apply, momentKernel, pow_one]
    ring
  obtain ⟨hd,hv⟩ := V_deriv z
  have H := integral_Ioi_of_hasDerivAt_of_tendsto (bridge_cont z)
    (fun x hx => bridge_deriv z hx) (hi.sub hd) (bridge_infinity z)
  rw [integral_sub hi hd, show bridge z 0 = 0 by simp [bridge, score]] at H
  have he : (∫ x in Ioi (0:ℝ), (x/2-z)*integrand z x) =
      1/2*moment 1 z - z*profile z := by
    unfold moment profile
    rw [← integral_const_mul, ← integral_const_mul, ← integral_sub h1 h0]
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
    unfold momentKernel
    ring
  rw [he] at H
  convert hv.fun_sub (hasDerivAt_id' z) using 1
  · rfl
  unfold defect
  linarith

end Susceptibility.Graph.Volterra
