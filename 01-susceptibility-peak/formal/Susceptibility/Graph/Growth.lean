module

public import Susceptibility.Graph.PsiDerivative

/-!
Sharp exponential bound on Ψ for the spatial cutoff in §5.
-/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Susceptibility.Graph

theorem psi_small {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : psi t ≤ 4 := by
  have he : exponent t ≤ 49/384 := by
    have H := pow_le_pow_left₀ ht.1 ht.2 2
    unfold exponent
    linarith
  have hs : Real.exp (exponent t) ≤ 1/(1-49/384) :=
    (Real.exp_le_exp.mpr he).trans (Real.exp_bound_div_one_sub_of_interval
      (by norm_num) (by norm_num))
  have hl : 1+t+t^2 ≤ 3 := by linarith [ht.2, pow_le_pow_left₀ ht.1 ht.2 2]
  exact (psi_exp_bound ht.1).trans ((mul_le_mul hl hs
    (Real.exp_pos _).le (by norm_num)).trans (by norm_num))

def logDifference (t : ℝ) := Real.log (psi t) - (5/2)*Real.log t - t^2/24

theorem logDifference_slope {t : ℝ} (ht : 0 < t) :
    HasDerivAt logDifference (deriv psi t / psi t - (5/2)*t⁻¹ - 2*t/24) t := by
  have hp := zero_lt_one.trans_le (psi_ge_one convergence ht.le)
  have d := (psi_deriv ht).differentiableAt.hasDerivAt.log hp.ne'
  have H := (d.fun_sub ((Real.hasDerivAt_log ht.ne').const_mul (5/2 : ℝ))).fun_sub
    ((hasDerivAt_pow 2 t).div_const 24)
  norm_num at H
  exact H

theorem logDifference_anti : AntitoneOn logDifference (Ioi 0) := by
  have hd : DifferentiableOn ℝ logDifference (Ioi 0) :=
    fun _ hx => (logDifference_slope hx).differentiableAt.differentiableWithinAt
  refine antitoneOn_of_deriv_nonpos (convex_Ioi _) hd.continuousOn
    (hd.mono interior_subset) ?_
  intro t ht
  have ht' : 0 < t := interior_subset ht
  have hp := zero_lt_one.trans_le (psi_ge_one convergence ht'.le)
  rw [(logDifference_slope ht').deriv]
  field_simp
  linarith [signed_identity ht', p_small coefficient_bound ht'.le, polyQ_nonnegative ht'.le]

theorem psi_large {t : ℝ} (ht : 1 ≤ t) :
    psi t ≤ 4 * t^(5/2 : ℝ) * Real.exp (t^2/24) := by
  have ht' := zero_lt_one.trans_le ht
  have hp := zero_lt_one.trans_le (psi_ge_one convergence ht'.le)
  have H := logDifference_anti (show (1:ℝ) ∈ Ioi 0 from zero_lt_one) ht' ht
  have hl := Real.log_le_log (zero_lt_one.trans_le (psi_ge_one convergence zero_le_one))
    (psi_small ⟨zero_le_one, le_rfl⟩)
  unfold logDifference at H
  rw [Real.log_one] at H
  rw [Real.rpow_def_of_pos ht', ← Real.exp_log (by norm_num : (0 : ℝ) < 4),
    ← Real.exp_add, ← Real.exp_add, ← Real.exp_log hp]
  exact Real.exp_le_exp.mpr (by linarith)

theorem psi_sharp {t : ℝ} (ht : 0 ≤ t) :
    psi t ≤ 4 * (1+t^(8/3 : ℝ)) * Real.exp (t^2/24) := by
  rcases le_total t 1 with h|h
  · have hh : 1 ≤ 1+t^(8/3:ℝ) := le_add_of_nonneg_right (by positivity)
    have he := Real.one_le_exp_iff.mpr (show 0 ≤ t^2/24 by positivity)
    exact (psi_small ⟨ht,h⟩).trans (by
      simpa only [mul_one] using mul_le_mul
        (mul_le_mul_of_nonneg_left hh (show (0:ℝ) ≤ 4 by norm_num)) he
        zero_le_one (by positivity))
  · have hh := Real.rpow_le_rpow_of_exponent_le h (show (5/2:ℝ) ≤ 8/3 by norm_num)
    exact (psi_large h).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hh.trans (by linarith)) (by norm_num)) (by positivity))

theorem psi_spatial {u : ℝ} (hu : 0 ≤ u) :
    psi (64*u^3) ≤ 4 * (1+2^16*u^8) * Real.exp (512*u^6/3) := by
  have he : (64*u^3)^(8/3 : ℝ) = 2^16*u^8 := by
    rw [show 64*u^3 = (4*u)^3 by ring, ← Real.rpow_natCast_mul (by positivity)]
    norm_num
    ring
  have H := psi_sharp (show 0 ≤ 64*u^3 by positivity)
  rwa [he, show (64*u^3)^2/24 = 512*u^6/3 by ring] at H

theorem exp_lower : 8/3 < Real.exp 1 := by
  have H := (Real.summable_pow_div_factorial 1).sum_le_tsum (Finset.range 5)
    (fun n _ => by positivity)
  norm_num [Finset.sum_range_succ, Nat.factorial] at H
  rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  simp only [one_pow, one_div]
  linarith

theorem exp_upper : Real.exp 1 ≤ 11/4 := by
  have H := Real.exp_bound' zero_le_one le_rfl (show 0 < 5 by decide)
  norm_num [Finset.sum_range_succ, Nat.factorial] at H
  linarith

end Susceptibility.Graph
