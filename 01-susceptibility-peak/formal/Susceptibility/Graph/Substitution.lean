module

public import Susceptibility.Graph.Parts
public import Susceptibility.Graph.WeightCut

/-!
The substitution x = 16u² and the derivative multipliers in §5.
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
namespace Susceptibility.Graph

structure IntegralRep (a : ℝ) (f : ℝ → ℝ) : Prop where
  integrable : IntegrableOn f (Ioi 0)
  integral : (∫ x in Ioi (0 : ℝ), f x) = a

namespace IntegralRep
variable {a b : ℝ} {f g : ℝ → ℝ}

theorem add (h : IntegralRep a f) (j : IntegralRep b g) :
    IntegralRep (a+b) (fun x => f x + g x) :=
  ⟨h.integrable.add j.integrable, by
    rw [integral_add h.integrable j.integrable, h.integral, j.integral]⟩

theorem sub (h : IntegralRep a f) (j : IntegralRep b g) :
    IntegralRep (a-b) (fun x => f x - g x) :=
  ⟨h.integrable.sub j.integrable, by
    rw [integral_sub h.integrable j.integrable, h.integral, j.integral]⟩

theorem mul (h : IntegralRep a f) (c : ℝ) :
    IntegralRep (c*a) (fun x => c * f x) :=
  ⟨h.integrable.const_mul c, by rw [integral_const_mul, h.integral]⟩

theorem cong (h : IntegralRep a f) (he : ∀ x : ℝ, 0 < x → f x = g x) :
    IntegralRep a g := by
  refine ⟨h.integrable.congr_fun he measurableSet_Ioi, ?_⟩
  rw [← h.integral]
  exact setIntegral_congr_fun measurableSet_Ioi fun x hx => (he x hx).symm

theorem base (k : ℕ) (z : ℝ) : IntegralRep (moment k z) (momentKernel k z) :=
  ⟨momentKernel_integrable k z, rfl⟩

theorem first (k : ℕ) (z : ℝ) : IntegralRep (deriv (moment k) z)
    (fun x => score z x * momentKernel k z x) := by
  rw [moment_deriv]
  refine (((base (k+2) z).mul (1/2)).sub ((base (k+1) z).mul z)).cong ?_
  intro x _
  unfold score momentKernel
  ring

theorem second (k : ℕ) (z : ℝ) : IntegralRep (deriv (deriv (moment k)) z)
    (fun x => (score z x ^ 2 - x) * momentKernel k z x) := by
  rw [moment_deriv_two]
  refine (((first (k+2) z).mul (1/2)).sub
    ((base (k+1) z).add ((first (k+1) z).mul z))).cong ?_
  intro x _
  unfold score momentKernel
  ring

theorem third (k : ℕ) (z : ℝ) : IntegralRep (deriv (deriv (deriv (moment k))) z)
    (fun x => (score z x ^ 3 - 3*x*score z x) * momentKernel k z x) := by
  rw [moment_deriv_two]
  have h := ((((moment_diff_two (k+2) z).hasDerivAt.const_mul (1/2 : ℝ)).fun_sub
    ((moment_diff (k+1) z).hasDerivAt.fun_add
      ((hasDerivAt_id' z).fun_mul (moment_diff_two (k+1) z).hasDerivAt)))).deriv
  rw [one_mul] at h
  rw [h]
  refine (((second (k+2) z).mul (1/2)).sub
    ((first (k+1) z).add ((first (k+1) z).add ((second (k+1) z).mul z)))).cong ?_
  intro x _
  unfold score momentKernel
  ring

end IntegralRep

def multiplierD (d : ℕ) (z x : ℝ) :=
  if d = 0 then 1 else if d = 1 then score z x else
    if d = 2 then score z x ^ 2 - x else score z x ^ 3 - 3*x*score z x

def phiD (d : ℕ) := ((deriv : (ℝ → ℝ) → ℝ → ℝ)^[d]) phi

theorem scalar_deriv {f : ℝ → ℝ} (hd : Differentiable ℝ f) (c : ℝ) :
    deriv (fun x => c * f x) = fun x => c * deriv f x :=
  funext fun x => ((hd x).hasDerivAt.const_mul c).deriv

theorem phi_density {d : ℕ} (hd : d < 4) (z : ℝ) :
    IntegralRep (phiD d z) (fun x => (Real.sqrt (2*Real.pi)/8) *
      (multiplierD d z x * integrand z x)) := by
  let c := Real.sqrt (2*Real.pi)/8
  have he : phi = fun x => c * moment 0 x := by unfold phi; rw [profile_eq_moment]
  unfold phiD
  rw [he]
  interval_cases d
  · simpa only [c, multiplierD, ite_true, momentKernel, pow_zero, one_mul, Function.iterate_zero_apply] using
      (IntegralRep.base 0 z).mul c
  · rw [Function.iterate_one, scalar_deriv (moment_diff _)]
    simpa [c, multiplierD, momentKernel] using (IntegralRep.first 0 z).mul c
  · rw [Function.iterate_succ_apply', Function.iterate_one, scalar_deriv (moment_diff _),
        scalar_deriv (moment_diff_two _)]
    simpa [c, multiplierD, momentKernel] using (IntegralRep.second 0 z).mul c
  · rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_one,
        scalar_deriv (moment_diff _), scalar_deriv (moment_diff_two _),
        scalar_deriv (moment_diff_three _)]
    simpa [c, multiplierD, momentKernel] using (IntegralRep.third 0 z).mul c

def spatial (u : ℝ) := 16*u^2

theorem spatial_derivative (u : ℝ) (_hu : u ∈ Ioi (0 : ℝ)) :
    HasDerivWithinAt spatial (32*u) (Ioi 0) u := by
  have hd := (hasDerivAt_pow 2 u).const_mul (16:ℝ)
  rw [show (16:ℝ)*(↑(2:ℕ)*u^(2-1:ℕ)) = 32*u by norm_num; ring] at hd
  exact hd.hasDerivWithinAt

theorem spatial_inj : InjOn spatial (Ioi 0) := by
  intro u hu v hv he
  unfold spatial at he
  have hu' : 0 < u := hu
  have hv' : 0 < v := hv
  nlinarith [mul_eq_zero.mp (show (u-v)*(u+v) = 0 by linarith)]

theorem spatial_cover : spatial '' Ioi 0 = Ioi 0 := by
  ext x
  constructor
  · rintro ⟨u,hu,rfl⟩
    exact show 0 < 16*u^2 from mul_pos (by norm_num) (pow_pos hu _)
  · intro hx
    refine ⟨Real.sqrt x / 4, div_pos (Real.sqrt_pos.mpr hx) (by norm_num), ?_⟩
    unfold spatial
    linarith [Real.sq_sqrt (show 0 ≤ x from le_of_lt hx)]

theorem IntegralRep.change {a : ℝ} {f : ℝ → ℝ} (h : IntegralRep a f) :
    IntegralRep a (fun u => |32*u| • f (spatial u)) := by
  constructor
  · have H := integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi
      spatial_derivative spatial_inj f
    rw [spatial_cover] at H
    exact H.mp h.integrable
  · have H := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
      spatial_derivative spatial_inj f
    rw [spatial_cover] at H
    exact H.symm.trans h.integral

def density (d : ℕ) (z u : ℝ) := multiplierD d z (spatial u) * psi (64*u^3) *
  Real.exp (-kernel (spatial u) z)

theorem spatial_integral {d : ℕ} (hd : d < 4) (z : ℝ) : IntegralRep (phiD d z) (density d z) := by
  refine (phi_density hd z).change.cong ?_
  intro u hu
  have he (b : ℝ) : (spatial u)^b = (4*u)^(2*b) := by
    rw [show spatial u = (4*u)^2 by unfold spatial; ring,
      ← Real.rpow_natCast_mul (by positivity), Nat.cast_ofNat]
  have h1 : (spatial u)^(-(1/2 : ℝ)) = (4*u)⁻¹ := by
    rw [he, show (2:ℝ)*(-(1/2)) = -1 by norm_num, Real.rpow_neg_one]
  have h2 : (spatial u)^(3/2 : ℝ) = 64*u^3 := by
    rw [he, show (2:ℝ)*(3/2) = 3 by norm_num, Real.rpow_ofNat]
    ring
  unfold density integrand
  rw [h1,h2, smul_eq_mul, abs_of_pos (by positivity)]
  field_simp
  ring

end Susceptibility.Graph
