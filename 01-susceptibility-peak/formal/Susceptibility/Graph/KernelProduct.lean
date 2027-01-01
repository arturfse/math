module

public import Susceptibility.Graph.BetaProduct

/-!
Summation of the beta products on a finite interval. A multiple of the
beta density with indices (1/2,1/2) dominates the absolute series.
-/

@[expose] public section
noncomputable section
open Set MeasureTheory Finset
namespace Susceptibility.Graph.Volterra

theorem H_pos {x : ℝ} (hx : 0 < x) : 0 < H x := by
  have hp := zero_lt_one.trans_le
    (psi_ge_one convergence (Real.rpow_nonneg hx.le (3/2:ℝ)))
  unfold H
  positivity

theorem H_meas : Measurable H := by
  have h : Measurable psi := Measurable.tsum fun _ =>
    measurable_const.mul (measurable_id.pow_const _)
  unfold H
  exact ((measurable_id.pow_const _).mul (h.comp (measurable_id.pow_const _))).div_const _

def cap (s : ℝ) := psi (s^(3/2:ℝ)) / Real.sqrt (2*Real.pi)

theorem H_cap {x s : ℝ} (hx : 0 < x) (hxs : x ≤ s) :
    H x ≤ cap s * x^(1/2-1:ℝ) := by
  have hu := Real.rpow_le_rpow hx.le hxs (show (0:ℝ) ≤ 3/2 by norm_num)
  have he : psi (x^(3/2:ℝ)) ≤ psi (s^(3/2:ℝ)) :=
    (series_summable (by positivity)).tsum_le_tsum
      (fun i => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hu i)
        (weight_pos i).le)
      (series_summable ((Real.rpow_nonneg hx.le _).trans hu))
  rw [H, cap, show (1/2-1:ℝ) = -(1/2) by ring, mul_comm _ (x^_),
    ← mul_div_assoc]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left he (by positivity)) (by positivity)

theorem beta_bound {s : ℝ} (hs : 0 < s) :
    IntegrableOn (fun x => H x * (2*H (s-x))) (Ioo 0 s) := by
  have hm : Measurable (fun x => H x * (2*H (s-x))) :=
    H_meas.mul (measurable_const.mul (H_meas.comp (measurable_const.sub measurable_id)))
  refine Integrable.mono'
    ((beta_integrable (by norm_num : (0:ℝ) < 1/2) (by norm_num : (0:ℝ) < 1/2)
      hs).const_mul (2*(cap s)^2)) hm.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem (measurableSet_Ioo (a := 0) (b := s))] with x hx
  have hx' := sub_pos.mpr hx.2
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (H_pos hx.1).le
    (mul_nonneg (by norm_num) (H_pos hx').le))]
  refine (mul_le_mul (H_cap hx.1 hx.2.le) (mul_le_mul_of_nonneg_left
    (H_cap hx' (sub_le_self s hx.1.le)) (by norm_num))
      (mul_nonneg (by norm_num) (H_pos hx').le)
      ((H_pos hx.1).le.trans (H_cap hx.1 hx.2.le))).trans_eq ?_
  unfold betaKernel
  ring

def positiveDiagonal (s : ℝ) (n : ℕ) (x : ℝ) :=
  ∑ i ∈ range (n+1), leftTerm x i * (2*leftTerm (s-x) (n-i))

theorem diagonal_bound {s x : ℝ} (hx : x ∈ Ioo 0 s) (n : ℕ) :
    ‖diagonal s n x‖ ≤ positiveDiagonal s n x := by
  refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
  rw [product, Real.norm_eq_abs, abs_mul, abs_of_pos (left_pos hx.1 _)]
  exact mul_le_mul_of_nonneg_left (right_bound (sub_pos.mpr hx.2) _) (left_pos hx.1 _).le

theorem positive_sum {s x : ℝ} (hx : x ∈ Ioo 0 s) :
    HasSum (fun n => positiveDiagonal s n x) (H x * (2*H (s-x))) := by
  have ha := has_left hx.1
  have hb := (has_left (sub_pos.mpr hx.2)).mul_left 2
  rw [← ha.tsum_eq, ← hb.tsum_eq]
  exact hasSum_sum_range_mul_of_summable_norm ha.summable.norm hb.summable.norm

theorem diagonal_sum {s x : ℝ} (hx : x ∈ Ioo 0 s) :
    HasSum (fun n => diagonal s n x) (H x * C (s-x)) := by
  have ha := has_left hx.1
  have hb := has_right (sub_pos.mpr hx.2)
  rw [← ha.tsum_eq, ← hb.tsum_eq]
  exact hasSum_sum_range_mul_of_summable_norm ha.summable.norm hb.summable.norm

def kernelProduct (s : ℝ) := ∫ x in Ioo (0:ℝ) s, H x * C (s-x)

theorem integrated_product {s : ℝ} (hs : 0 < s) :
    HasSum (fun n => ∫ x in Ioo (0:ℝ) s, diagonal s n x) (kernelProduct s) := by
  have hm := ae_restrict_mem (measurableSet_Ioo (a := 0) (b := s)) (μ := volume)
  refine hasSum_integral_of_dominated_convergence (F := diagonal s)
    (f := fun x => H x * C (s-x)) (positiveDiagonal s) ?_
    (fun n => hm.mono fun _ hx => diagonal_bound hx n)
    (hm.mono fun _ hx => (positive_sum hx).summable) ?_
    (hm.mono fun _ hx => diagonal_sum hx)
  · intro n
    exact (integrable_finsetSum _ (fun i (_ : i ∈ range (n+1)) =>
      product_integrable hs i (n-i))).aestronglyMeasurable
  · exact (beta_bound hs).congr (hm.mono fun _ hx => (positive_sum hx).tsum_eq.symm)

theorem mass_sum {s : ℝ} (hs : 0 < s) :
    HasSum (massTerm s) (-2 * (kernelProduct s + 1)) := by
  have H := ((hasSum_nat_add_iff' 1).mpr (integrated_product hs)).mul_left (-2)
  rw [sum_range_one, diagonal_zero hs, sub_neg_eq_add] at H
  convert H using 1
  funext n
  rw [diagonal_succ hs]
  ring

theorem kernelProduct_eq {s : ℝ} (hs : 0 < s) :
    kernelProduct s = -1 - mass s / 2 := by
  unfold mass
  linarith [(mass_sum hs).tsum_eq]

theorem massTerm_eq {x : ℝ} (hx : 0 < x) (n : ℕ) :
    massTerm x n = (x^2 * leftTerm x n)/(index n + 1) := by
  rw [massTerm, leftTerm, show index n+1 = index n-1+2 by ring, Real.rpow_add hx,
    Real.rpow_ofNat]
  ring

theorem mass_bound {s : ℝ} (hs : 0 < s) :
    mass s ∈ Set.Icc (0:ℝ) (s^2*H s) := by
  have h (n : ℕ) : 0 ≤ massTerm s n := by
    rw [massTerm_eq hs]
    have := left_pos hs n
    have := index_pos n
    positivity
  constructor
  · exact tsum_nonneg h
  · rw [← (has_left hs).tsum_eq, ← tsum_mul_left]
    exact (mass_sum hs).summable.tsum_le_tsum (fun n => by
      rw [massTerm_eq hs]
      exact div_le_self (mul_nonneg (sq_nonneg _) (left_pos hs _).le)
        (le_add_of_nonneg_left (index_pos _).le)) ((has_left hs).summable.mul_left _)

end Susceptibility.Graph.Volterra
