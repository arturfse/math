module

public import Susceptibility.Graph.Residual
public import Mathlib.Analysis.Calculus.SmoothSeries

/-!
Termwise differentiation of Ψ and the signed remainder identity.
-/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Susceptibility.Graph

def seriesSlope (k : ℕ) (x : ℝ) := weight k * ((k:ℝ) * x^(k-1))

theorem seriesSlope_bound {r x : ℝ} (hr : 1 ≤ r) (hx : x ∈ Ioo 0 r) (k : ℕ) :
    ‖seriesSlope k x‖ ≤ weight k * (2*r)^k := by
  have hx' := hx.1
  have hk : (k : ℝ) ≤ 2^k := by exact_mod_cast (Nat.lt_two_pow_self (n := k)).le
  have hw := weight_pos k
  unfold seriesSlope
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), mul_pow]
  exact mul_le_mul_of_nonneg_left (mul_le_mul hk
    ((pow_le_pow_left₀ hx'.le hx.2.le _).trans (pow_le_pow_right₀ hr (Nat.sub_le _ _)))
    (by positivity) (by positivity)) hw.le

theorem psi_deriv {t : ℝ} (ht : 0 < t) :
    HasDerivAt psi (∑' k, seriesSlope k t) t := by
  have h : t ∈ Ioo 0 (t+1) := ⟨ht, by linarith⟩
  exact hasDerivAt_tsum_of_isPreconnected
    (g := fun n x => weight n * x^n) (g' := seriesSlope)
    (series_summable (show 0 ≤ 2*(t+1) by positivity)) isOpen_Ioo isPreconnected_Ioo
    (fun n y _ => (hasDerivAt_pow n y).const_mul (weight n))
    (fun n _ hy => seriesSlope_bound (by linarith) hy n) h (series_summable ht.le) h

theorem psi_weighted_deriv {t : ℝ} (ht : 0 < t) :
    HasSum (fun k : ℕ => (k : ℝ) * weight k * t^k) (t * deriv psi t) := by
  rw [(psi_deriv ht).deriv]
  have hs : Summable fun k => seriesSlope k t :=
    (series_summable (show 0 ≤ 2*(t+1) by positivity)).of_norm_bounded
      fun k => seriesSlope_bound (by linarith) ⟨ht,by linarith⟩ k
  convert hs.hasSum.mul_left t using 1
  funext k
  cases k with
  | zero => simp [seriesSlope]
  | succ k =>
    unfold seriesSlope
    rw [pow_succ, Nat.add_sub_cancel]
    ring

theorem signed_identity {t : ℝ} (ht : 0 < t) :
    t * deriv psi t = (2+t^2/12) * psi t + seriesP t - polyQ t := by
  have H : HasSum (fun k : ℕ => weight k * t^k) (psi t) :=
    (series_summable ht.le).hasSum
  have hd := (hasSum_nat_add_iff' 4).mpr (psi_weighted_deriv ht)
  have h4 := (hasSum_nat_add_iff' 4).mpr H
  have h2 := (hasSum_nat_add_iff' 2).mpr H
  have G := (hd.sub (h4.mul_left 2)).sub (h2.mul_left (t^2/12))
  have he : ∀ k : ℕ, (↑(k+4 : ℕ) * weight (k+4) * t^(k+4) -
      2 * (weight (k+4)*t^(k+4)) - t^2/12 * (weight (k+2)*t^(k+2))) =
      residualCoefficient k * t^(k+4) := by
    intro k
    unfold residualCoefficient
    push_cast
    ring
  simp_rw [he] at G
  have hp := G.unique (p_summable coefficient_bound ht.le).hasSum
  norm_num [Finset.sum_range_succ, show weight 0 = 1 by simp [weight],
    weight_one, weight_two, weight_three] at hp
  unfold polyQ seriesP
  linarith

theorem signed_density {x : ℝ} (hx : 0 < x) :
    let t := x ^ (3/2 : ℝ)
    t * deriv psi t = (2+x^3/12+(ppart - qpart) x) * psi t := by
  have ht := Real.rpow_pos_of_pos hx (3/2 : ℝ)
  have hp := zero_lt_one.trans_le (psi_ge_one convergence ht.le)
  dsimp only
  rw [signed_identity ht, ← Real.rpow_mul_natCast hx.le]
  norm_num only [Nat.cast_ofNat, show (3/2:ℝ)*2 = 3 by norm_num, Real.rpow_ofNat]
  rw [Pi.sub_apply, ppart, qpart]
  field_simp
  ring

end Susceptibility.Graph
