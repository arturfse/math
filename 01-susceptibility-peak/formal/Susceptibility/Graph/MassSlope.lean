module

public import Susceptibility.Graph.Exchange

/-!
The beta convolution is minus one minus half the primitive of x H(x).
This formula also gives both boundary terms after multiplication by E.
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
namespace Susceptibility.Graph.Volterra

theorem massTerm_deriv {x : ℝ} (hx : 0 < x) (n : ℕ) :
    HasDerivAt (fun y => massTerm y n) (x * leftTerm x n) x := by
  have hp := index_pos n
  convert (rpow_slope hx (index n+1)).const_mul (A n / (index n+1)) using 1
  · rfl
  unfold leftTerm
  rw [Real.rpow_add_one hx.ne', Real.rpow_sub hx, Real.rpow_one]
  field_simp

theorem left_monotone {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) (n : ℕ) :
    ‖x * leftTerm x n‖ ≤ y * leftTerm y n := by
  have hy := hx.trans_le hxy
  rw [Real.norm_eq_abs, abs_of_pos (mul_pos hx (left_pos hx n)), leftTerm, leftTerm,
    mul_left_comm, mul_left_comm y, mul_comm x (x^_), mul_comm y (y^_),
    ← Real.rpow_add_one hx.ne' (index n-1),
    ← Real.rpow_add_one hy.ne' (index n-1), sub_add_cancel]
  have hw := weight_pos n
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hx.le hxy (index_pos n).le)
    (by unfold A; positivity)

theorem mass_deriv {x : ℝ} (hx : 0 < x) : HasDerivAt mass (x * H x) x := by
  have h : x ∈ Ioo 0 (x+1) := ⟨hx,by linarith⟩
  rw [← (has_left hx).tsum_eq, ← tsum_mul_left]
  exact hasDerivAt_tsum_of_isPreconnected
    (g := fun n y => massTerm y n) (g' := fun n y => y * leftTerm y n)
    ((has_left (show 0 < x+1 by positivity)).summable.mul_left (x+1))
    isOpen_Ioo isPreconnected_Ioo (fun n y hy => massTerm_deriv hy.1 n)
    (fun n _ hy => left_monotone hy.1 hy.2.le n) h (mass_sum hx).summable h

def edge (z x : ℝ) := E z x + mass x * E z x / 2

theorem E_zero (z : ℝ) : E z 0 = 1 := by simp [E, kernel]

theorem E_infinity (z : ℝ) : Tendsto (E z) atTop (𝓝 0) := by
  refine tendsto_const_nhds.squeeze' (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot)
    (Eventually.of_forall fun x => (Real.exp_pos _).le) ?_
  filter_upwards [eventually_ge_atTop (5:ℝ)] with x hx
  change Real.exp _ ≤ Real.exp (-x)
  apply Real.exp_le_exp.mpr
  unfold kernel
  linarith [mul_nonneg (show 0 ≤ x by linarith) (sq_nonneg (x-2*z)),
    mul_nonneg (show 0 ≤ x by linarith) (show 0 ≤ x^2-24 by nlinarith)]

theorem mass_zero : mass 0 = 0 := by
  have h : massTerm 0 = fun _ => 0 := by
    funext n
    have hn := index_pos n
    rw [massTerm, Real.zero_rpow (by positivity), mul_zero]
  rw [mass, h, tsum_zero]

theorem edge_zero (z : ℝ) : edge z 0 = 1 := by simp [edge, E_zero, mass_zero]

theorem edge_bound (z : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ mass x * E z x ∧ mass x * E z x ≤ x * boundary z x / 8 := by
  rcases hx.eq_or_lt with h|h
  · subst x
    simp [mass_zero]
  have hp : 0 < E z x := Real.exp_pos _
  refine ⟨mul_nonneg (mass_bound h).1 hp.le,
    (mul_le_mul_of_nonneg_right (mass_bound h).2 hp.le).trans_eq ?_⟩
  rw [boundary, ← H_E]
  ring

theorem edge_infinity (z : ℝ) : Tendsto (edge z) atTop (𝓝 0) := by
  have hu := (x_boundary_infinity z).div_const 8
  rw [zero_div] at hu
  have hm : Tendsto (fun x => mass x * E z x) atTop (𝓝 0) :=
    tendsto_const_nhds.squeeze' hu
      ((eventually_ge_atTop 0).mono fun _ hx => (edge_bound z hx).1)
      ((eventually_ge_atTop 0).mono fun _ hx => (edge_bound z hx).2)
  unfold edge
  simpa only [zero_div, add_zero] using (E_infinity z).add (hm.div_const 2)

theorem edge_cont (z : ℝ) : ContinuousWithinAt (edge z) (Ici 0) 0 := by
  have ht := boundary_cont z
  rw [ContinuousWithinAt, show boundary z 0 = 0 by simp [boundary]] at ht
  have hu := ((tendsto_nhdsWithin_of_tendsto_nhds
    (s := Ici 0) (tendsto_id (x := 𝓝 (0:ℝ)))).mul ht).div_const 8
  rw [zero_mul, zero_div] at hu
  have hh : ∀ᶠ x in 𝓝[Ici (0:ℝ)] 0, 0 ≤ x := self_mem_nhdsWithin
  have hm : Tendsto (fun x => mass x * E z x) (𝓝[Ici (0:ℝ)] 0) (𝓝 0) :=
    tendsto_const_nhds.squeeze' hu (hh.mono fun _ hx => (edge_bound z hx).1)
      (hh.mono fun _ hx => (edge_bound z hx).2)
  have he : ContinuousWithinAt (E z) (Ici 0) 0 :=
    (kernel_slope z 0).continuousAt.continuousWithinAt
  rw [ContinuousWithinAt, E_zero] at he
  rw [ContinuousWithinAt, edge_zero]
  unfold edge
  simpa only [zero_div, add_zero] using he.add (hm.div_const 2)

theorem edge_deriv (z : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (edge z) (radial z x + 1/2 * momentKernel 1 z x) x := by
  have h := kernel_slope z x
  convert h.fun_add (((mass_deriv hx).fun_mul h).div_const 2) using 1
  · rfl
  rw [radial, kernelProduct_eq hx, momentKernel, ← H_E]
  unfold E rate
  ring

theorem radial_integral (z : ℝ) :
    (∫ x in Ioi (0:ℝ), radial z x) = -1 - moment 1 z / 2 := by
  have hi := (exchange z).1
  have hm := (momentKernel_integrable 1 z).const_mul (1/2:ℝ)
  have H := integral_Ioi_of_hasDerivAt_of_tendsto (edge_cont z)
    (fun x hx => edge_deriv z hx) (hi.add hm) (edge_infinity z)
  rw [integral_add hi hm, integral_const_mul, edge_zero] at H
  unfold moment
  linarith

theorem difference_past (z : ℝ) :
    defect z = ∫ x in Ioi (0:ℝ), difference (z-x) * integrand z x := by
  obtain ⟨_,hv,he⟩ := exchange z
  have h0 := (integrand_integrable z).const_mul z
  have h1 := momentKernel_integrable 1 z
  have h : (fun x => difference (z-x) * integrand z x) =
      fun x => V (z-x)*integrand z x - (z*integrand z x - momentKernel 1 z x) := by
    funext x
    unfold difference momentKernel
    ring
  erw [h, integral_sub hv (h0.sub h1), integral_sub h0 h1, integral_const_mul, ← he,
    radial_integral, defect]
  unfold profile moment
  ring

end Susceptibility.Graph.Volterra
