module

public import Susceptibility.Graph.Parts
public import Susceptibility.Graph.Volterra

/-!
A companion to the excursion series. The coefficient at degree n is
divided by (3n−1)/2. After putting t = x^(3/2), the companion C satisfies
x C'(x) = H(x) for the unweighted density H.
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
namespace Susceptibility.Graph.Volterra

def index (n : ℕ) : ℝ := (3*(n:ℝ)+1)/2
def coeff (n : ℕ) := weight n / (index n - 1)
def companion (t : ℝ) := ∑' n, coeff n * t^n
def H (x : ℝ) := x^(-(1/2:ℝ)) * psi (x^(3/2:ℝ)) / Real.sqrt (2*Real.pi)
def C (x : ℝ) := x^(-(1/2:ℝ)) * companion (x^(3/2:ℝ)) / Real.sqrt (2*Real.pi)
def E (z x : ℝ) := Real.exp (-kernel x z)
def U (z x : ℝ) := C x * E z x
def rate (z x : ℝ) := (x-z)^2/2

theorem index_pos (n : ℕ) : 0 < index n := by unfold index; positivity
theorem index_gt {n : ℕ} (hn : 0 < n) : 2 ≤ index n := by
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  unfold index
  linarith

theorem coeff_zero : coeff 0 = -2 := by norm_num [coeff, weight, index]

theorem coeff_eq (n : ℕ) : (index n - 1)*coeff n = weight n := by
  have h : index n - 1 ≠ 0 := by
    rcases n with _|n
    · norm_num [index]
    · linarith [index_gt (show 0 < n+1 by omega)]
  exact mul_div_cancel₀ _ h

theorem coeff_pos {n : ℕ} (hn : 0 < n) : 0 < coeff n :=
  div_pos (weight_pos n) (by linarith [index_gt hn])

theorem coeff_upper {n : ℕ} (hn : 0 < n) : coeff n ≤ weight n :=
  div_le_self (weight_pos n).le (by linarith [index_gt hn])

theorem coeff_bound (n : ℕ) : |coeff n| ≤ 2 * weight n := by
  rcases n with _|n
  · norm_num [coeff_zero, weight]
  · have h : 0 < n+1 := Nat.succ_pos _
    rw [abs_of_pos (coeff_pos h)]
    linarith [coeff_upper h, weight_pos (n+1)]

theorem companion_sum {t : ℝ} (ht : 0 ≤ t) :
    Summable fun n => coeff n * t^n := by
  apply ((series_summable ht).mul_left 2).of_norm_bounded
  intro n
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg ht _), ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (coeff_bound n) (pow_nonneg ht _)

theorem companion_tail {t : ℝ} (ht : 0 ≤ t) :
    companion t + 2 ∈ Icc (0:ℝ) (psi t - 1) := by
  have H := (companion_sum ht).sum_add_tsum_nat_add 1
  have G := (series_summable ht).sum_add_tsum_nat_add 1
  unfold companion psi
  rw [← H, ← G, Finset.sum_range_one, Finset.sum_range_one, coeff_zero,
    show weight 0 = 1 by simp [weight], pow_zero, mul_one, mul_one]
  have hs : Summable (fun n => coeff (n+1)*t^(n+1)) :=
    (summable_nat_add_iff 1).mpr (companion_sum ht)
  have ht' : Summable (fun n => weight (n+1)*t^(n+1)) :=
    (summable_nat_add_iff 1).mpr (series_summable ht)
  constructor
  · linarith [show 0 ≤ ∑' n : ℕ, coeff (n+1)*t^(n+1) from
      tsum_nonneg fun n => mul_nonneg (coeff_pos (Nat.succ_pos n)).le (pow_nonneg ht _)]
  · linarith [hs.tsum_le_tsum (fun n => mul_le_mul_of_nonneg_right
      (coeff_upper (Nat.succ_pos n)) (pow_nonneg ht _)) ht']

theorem companion_bound {t : ℝ} (ht : 0 ≤ t) : |companion t| ≤ 2*psi t := by
  obtain ⟨hl,hu⟩ := companion_tail ht
  rw [abs_le]
  constructor <;> linarith [psi_ge_one convergence ht]

def slope (n : ℕ) (t : ℝ) := coeff n * ((n:ℝ)*t^(n-1))

theorem slope_bound {r x : ℝ} (hr : 1 ≤ r) (hx : x ∈ Ioo 0 r) (k : ℕ) :
    ‖slope k x‖ ≤ 2*(weight k * (2*r)^k) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (seriesSlope_bound hr hx k) (by norm_num))
  unfold slope seriesSlope
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul (weight k), abs_of_pos (weight_pos k),
    ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (coeff_bound k) (abs_nonneg _)

theorem companion_deriv {t : ℝ} (ht : 0 < t) :
    HasDerivAt companion (∑' k, slope k t) t := by
  have h : t ∈ Ioo 0 (t+1) := ⟨ht, by linarith⟩
  exact hasDerivAt_tsum_of_isPreconnected
    (g := fun n x => coeff n * x^n) (g' := slope)
    ((series_summable (show 0 ≤ 2*(t+1) by positivity)).mul_left 2)
    isOpen_Ioo isPreconnected_Ioo
    (fun n y _ => (hasDerivAt_pow n y).const_mul (coeff n))
    (fun n _ hy => slope_bound (by linarith) hy n) h (companion_sum ht.le) h

theorem companion_identity {t : ℝ} (ht : 0 < t) :
    -(1/2)*companion t + (3/2)*t*deriv companion t = psi t := by
  have hs : Summable fun k => slope k t :=
    ((series_summable (show 0 ≤ 2*(t+1) by positivity)).mul_left 2).of_norm_bounded
      fun k => slope_bound (by linarith) ⟨ht,by linarith⟩ k
  rw [(companion_deriv ht).deriv]
  refine HasSum.unique (((companion_sum ht.le).hasSum.mul_left (-(1/2))).add
    (hs.hasSum.mul_left (3/2*t))) ?_
  convert (series_summable ht.le).hasSum using 1
  funext k
  have he : t * ((k:ℝ)*t^(k-1)) = k * t^k := by
    cases k <;> simp [pow_succ]
    ring
  rw [← coeff_eq k]
  unfold slope index
  linear_combination 3/2 * coeff k * he
  rfl

theorem C_deriv {x : ℝ} (hx : 0 < x) : HasDerivAt C (H x/x) x := by
  have ht := Real.rpow_pos_of_pos hx (3/2 : ℝ)
  have hc := (companion_deriv ht).differentiableAt.hasDerivAt
  convert ((rpow_slope hx (-(1/2))).fun_mul
    (hc.comp x (rpow_slope hx (3/2)))).div_const (Real.sqrt (2*Real.pi)) using 1
  · rfl
  unfold H
  rw [← companion_identity ht]
  simp only [Function.comp_apply]
  ring

theorem H_E (z x : ℝ) : H x * E z x = integrand z x := by
  unfold H E integrand
  ring

theorem C_bound {x : ℝ} (hx : 0 < x) : |C x| ≤ 2 * H x := by
  unfold C H
  rw [abs_div, abs_of_pos (show 0 < Real.sqrt (2*Real.pi) by positivity), abs_mul,
    abs_of_pos (Real.rpow_pos_of_pos hx _), ← mul_div_assoc, mul_left_comm]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (companion_bound (Real.rpow_nonneg hx.le _)) (by positivity))
    (by positivity)

theorem U_bound (z : ℝ) {x : ℝ} (hx : 0 < x) : |U z x| ≤ 2*integrand z x := by
  have he : 0 < E z x := Real.exp_pos _
  rw [U, abs_mul, abs_of_pos he, ← H_E, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (C_bound hx) he.le

theorem C_meas : Measurable C := by
  have h : Measurable companion := Measurable.tsum fun _ =>
    measurable_const.mul (measurable_id.pow_const _)
  unfold C
  exact ((measurable_id.pow_const _).mul (h.comp (measurable_id.pow_const _))).div_const _

theorem U_meas (z : ℝ) : Measurable (U z) := by
  have h : Measurable (E z) := by unfold E kernel; fun_prop
  exact C_meas.mul h

end Susceptibility.Graph.Volterra
