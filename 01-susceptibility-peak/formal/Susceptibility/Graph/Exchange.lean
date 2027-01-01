module

public import Susceptibility.Graph.Primitive
public import Susceptibility.Graph.KernelProduct
public import Mathlib.MeasureTheory.Group.Prod

/-!
Fubini for the two companion factors. A shift in the second parameter
separates the product into integrable factors for each fixed z.
-/

@[expose] public section
noncomputable section
open Set MeasureTheory Filter
namespace Susceptibility.Graph.Volterra

def pair (z : ℝ) (p : ℝ × ℝ) :=
  density (z-p.1) p.2 * integrand z p.1

def rectangle (z : ℝ) :=
  (Ioi (0:ℝ) ×ˢ Ioi (0:ℝ)).indicator (pair z)

def triangle (z s x : ℝ) := rectangle z (x,s-x)

def radial (z s : ℝ) := kernelProduct s * rate z s * E z s

theorem E_shift (z x y : ℝ) : E z x * E (z-x) y = E z (x+y) := by
  rw [E, E, E, ← Real.exp_add]
  congr 1
  unfold kernel
  ring

theorem E_bound (z : ℝ) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    E (z-x) y ≤ Real.exp ((z+1)^4) * E (z+1) y := by
  rw [E, E, ← Real.exp_add, Real.exp_le_exp]
  unfold kernel
  nlinarith [sq_nonneg (y-(z+1)^2), mul_nonneg hx.le (sq_nonneg y),
    mul_nonneg (sq_nonneg (z-x)) hy.le, sq_nonneg ((z+1)^2)]

theorem pair_bound (z : ℝ) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    ‖pair z (x,y)‖ ≤ 3 * Real.exp ((z+1)^4) *
    (momentKernel 2 z x * integrand (z+1) y +
     integrand z x * momentKernel 2 (z+1) y +
     z^2 * (integrand z x * integrand (z+1) y)) := by
  have hr : 2*rate (z-x) y ≤ 3*(x^2+y^2+z^2) := by
    unfold rate
    linarith [sq_nonneg (x-y), sq_nonneg (x+z), sq_nonneg (y+z)]
  have he := mul_le_mul_of_nonneg_left (E_bound z hx hy) (H_pos hy).le
  rw [H_E, mul_left_comm, H_E] at he
  have hu := (U_bound (z-x) hy).trans (mul_le_mul_of_nonneg_left he (by norm_num))
  have hi := integrand_pos convergence z hx
  have hv := integrand_pos convergence (z+1) hy
  have ht : 0 ≤ rate (z-x) y := by unfold rate; positivity
  change ‖rate (z-x) y * U (z-x) y * integrand z x‖ ≤ _
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg ht, abs_of_pos hi]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu ht) hi.le).trans ?_
  unfold momentKernel
  linarith [mul_le_mul_of_nonneg_right hr
    (show 0 ≤ Real.exp ((z+1)^4)*integrand (z+1) y*integrand z x by positivity)]

theorem pair_meas (z : ℝ) : Measurable (pair z) := by
  have hc : Measurable (fun p : ℝ × ℝ => C p.2) := C_meas.comp measurable_snd
  have hi : Measurable (fun p : ℝ × ℝ => integrand z p.1) :=
    (integrand_measurable z).comp measurable_fst
  have hr : Measurable (fun p : ℝ × ℝ => rate (z-p.1) p.2) := by unfold rate; fun_prop
  have he : Measurable (fun p : ℝ × ℝ => E (z-p.1) p.2) := by unfold E kernel; fun_prop
  exact (hr.mul (hc.mul he)).mul hi

theorem rectangle_integrable (z : ℝ) :
    Integrable (rectangle z) (volume.prod volume) := by
  rw [rectangle, integrable_indicator_iff (measurableSet_Ioi.prod measurableSet_Ioi)]
  have h1 := (momentKernel_integrable 2 z).mul_prod (integrand_integrable (z+1))
  have h2 := (integrand_integrable z).mul_prod (momentKernel_integrable 2 (z+1))
  have h3 := ((integrand_integrable z).mul_prod (integrand_integrable (z+1))).const_mul (z^2)
  have hi := ((h1.add h2).add h3).const_mul (3 * Real.exp ((z+1)^4))
  rw [Measure.prod_restrict] at hi
  refine Integrable.mono' hi (pair_meas z).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioi)] with p hp
  exact pair_bound z hp.1 hp.2

theorem triangle_integrable (z : ℝ) :
    Integrable (Function.uncurry (triangle z)) (volume.prod volume) :=
  (measurePreserving_prod_sub_swap volume volume).integrable_comp_of_integrable
    (rectangle_integrable z)

theorem triangle_left (z x : ℝ) :
    (∫ s : ℝ, triangle z s x) =
      (Ioi (0:ℝ)).indicator (fun u => V (z-u)*integrand z u) x := by
  unfold triangle
  rw [integral_sub_right_eq_self (fun y => rectangle z (x,y)) x]
  by_cases hx : 0 < x
  · rw [indicator_of_mem hx, V, ← integral_mul_const, ← integral_indicator measurableSet_Ioi]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    dsimp only
    by_cases hy : 0 < y
    · rw [rectangle, indicator_of_mem (show (x,y) ∈ Ioi (0:ℝ) ×ˢ Ioi (0:ℝ) from ⟨hx,hy⟩),
        indicator_of_mem hy]
      rfl
    · rw [rectangle, indicator_of_notMem (show (x,y) ∉ Ioi (0:ℝ) ×ˢ Ioi (0:ℝ)
        from fun h => hy h.2), indicator_of_notMem hy]
  · rw [indicator_of_notMem hx]
    simp [rectangle, indicator, hx]

theorem triangle_right (z s : ℝ) :
    (∫ x : ℝ, triangle z s x) = (Ioi (0:ℝ)).indicator (radial z) s := by
  by_cases hs : 0 < s
  · rw [indicator_of_mem hs, radial, kernelProduct, ← integral_mul_const, ← integral_mul_const,
      ← integral_indicator measurableSet_Ioo]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    by_cases hx : x ∈ Ioo (0:ℝ) s
    · rw [triangle, rectangle, indicator_of_mem
        (show (x,s-x) ∈ Ioi (0:ℝ) ×ˢ Ioi (0:ℝ) from ⟨hx.1,sub_pos.mpr hx.2⟩),
        indicator_of_mem hx]
      change rate (z-x) (s-x) * (C (s-x)*E (z-x) (s-x)) * integrand z x = _
      rw [← H_E, show rate (z-x) (s-x) = rate z s by unfold rate; ring]
      have he := E_shift z x (s-x)
      rw [add_sub_cancel] at he
      linear_combination rate z s * C (s-x) * H x * he
    · rw [triangle, rectangle, indicator_of_notMem
        (show (x,s-x) ∉ Ioi (0:ℝ) ×ˢ Ioi (0:ℝ) from fun h => hx ⟨h.1,sub_pos.mp h.2⟩),
        indicator_of_notMem hx]
  · have h0 : ∀ x : ℝ, triangle z s x = 0 := by
      intro x
      exact indicator_of_notMem
        (show (x,s-x) ∉ Ioi (0:ℝ) ×ˢ Ioi (0:ℝ) from fun h => hs (lt_trans h.1 (sub_pos.mp h.2))) _
    simp [h0, indicator_of_notMem (show s ∉ Ioi (0:ℝ) from hs)]

theorem exchange (z : ℝ) :
    IntegrableOn (radial z) (Ioi 0) ∧
    IntegrableOn (fun x => V (z-x) * integrand z x) (Ioi 0) ∧
    (∫ s in Ioi (0:ℝ), radial z s) =
      ∫ x in Ioi (0:ℝ), V (z-x) * integrand z x := by
  have h := triangle_integrable z
  have h1 := h.integral_prod_left
  have h2 := h.integral_prod_right
  have he := integral_integral_swap (f := triangle z) h
  simp only [Function.uncurry_apply_pair, triangle_right, triangle_left] at h1 h2 he
  rw [← integrable_indicator_iff measurableSet_Ioi, ← integrable_indicator_iff measurableSet_Ioi,
    ← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi]
  exact ⟨h1,h2,he⟩

end Susceptibility.Graph.Volterra
