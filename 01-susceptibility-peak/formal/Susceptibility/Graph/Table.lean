module

public import Susceptibility.Graph.TaylorCut

/-!
The integral coefficients in §5 via a triangular recurrence. Only the
first row needs the excursion weights and the scalar moments.
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
namespace Susceptibility.Graph

def W (j : ℕ) := weight j * 64^j
def alpha : ℝ := 2048/3
def unitKernel (s : ℕ) (u : ℝ) := u^s * Real.exp (-alpha * u^6)
def M (s : ℕ) := ∫ u in Ioc (0:ℝ) 1, unitKernel s u
def entry (n k : ℕ) (u : ℝ) := u^(2*k) * realJet n u
def row (n k : ℕ) := ∫ u in Ioc (0:ℝ) 1, entry n k u

theorem row_initial (n : ℕ) : row n 0 = integratedJet n := by
  simp [row, entry, integratedJet]

theorem entry_integrable (n k : ℕ) : IntegrableOn (entry n k) (Ioc 0 1) :=
  ((continuous_id.pow (2*k)).mul (realJet_continuous n)).integrableOn_Icc.mono_set
    Ioc_subset_Icc_self

theorem unitKernel_integrable (s : ℕ) : IntegrableOn (unitKernel s) (Ioc 0 1) := by
  have hc : Continuous (unitKernel s) := by unfold unitKernel; fun_prop
  exact hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self

theorem entry_zero (k : ℕ) (u : ℝ) :
    entry 0 k u = ∑ j ∈ Finset.range 901, W j * unitKernel (2*k+3*j) u := by
  rw [entry, realJet_zero, show -(spatial u)^3/6 = -alpha * u^6 by
    unfold spatial alpha; ring, cutoffSeries, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold W unitKernel
  rw [mul_pow, pow_add, pow_mul]
  ring

theorem row_zero (k : ℕ) :
    row 0 k = ∑ j ∈ Finset.range 901, W j * M (2*k+3*j) := by
  have hi : ∀ j ∈ Finset.range 901, IntegrableOn
      (fun u => W j * unitKernel (2*k+3*j) u) (Ioc 0 1) :=
    fun j _ => (unitKernel_integrable _).const_mul _
  rw [row, funext (entry_zero k), integral_finsetSum _ hi]
  simp_rw [integral_const_mul, M]

theorem row_one (k : ℕ) : row 1 k = 128 * row 0 (k+2) := by
  unfold row
  rw [← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioc fun u _ => ?_
  unfold entry
  rw [realJet_one, spatial]
  ring

theorem row_succ (n k : ℕ) :
    row (n+2) k = 128 * row (n+1) (k+2) - 16*((n:ℝ)+1) * row n (k+1) := by
  unfold row
  rw [← integral_const_mul, ← integral_const_mul, ← integral_sub
    ((entry_integrable _ _).const_mul _) ((entry_integrable _ _).const_mul _)]
  refine setIntegral_congr_fun measurableSet_Ioc fun u _ => ?_
  unfold entry
  rw [realJet_succ, spatial]
  ring

theorem unitKernel_deriv (s : ℕ) (u : ℝ) :
    HasDerivAt (unitKernel (s+1))
      (((s:ℝ)+1) * unitKernel s u - 4096 * unitKernel (s+6) u) u := by
  convert (hasDerivAt_pow (s+1) u).fun_mul
    (((hasDerivAt_pow 6 u).const_mul (-alpha)).exp) using 1
  · rfl
  · unfold unitKernel alpha
    push_cast
    ring

theorem M_step (s : ℕ) : ((s:ℝ)+1)*M s = Real.exp (-alpha) + 4096*M (s+6) := by
  let f := fun u => ((s:ℝ)+1) * unitKernel s u - 4096 * unitKernel (s+6) u
  have h1 := (unitKernel_integrable s).const_mul ((s:ℝ)+1)
  have h2 := (unitKernel_integrable (s+6)).const_mul 4096
  have hi : IntervalIntegrable f volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr (h1.sub h2)
  have H := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun u _ => unitKernel_deriv s u) hi
  rw [intervalIntegral.integral_of_le zero_le_one,
    integral_sub h1 h2, integral_const_mul, integral_const_mul] at H
  simp only [unitKernel, one_pow, one_mul, mul_one, zero_pow (Nat.succ_ne_zero s),
    zero_mul, sub_zero] at H
  unfold M unitKernel
  linarith

theorem M_nonneg (s : ℕ) : 0 ≤ M s := by
  refine integral_nonneg_of_ae ?_
  filter_upwards [ae_restrict_mem (show MeasurableSet (Ioc (0:ℝ) 1) from measurableSet_Ioc)]
    with u hu
  exact mul_nonneg (pow_nonneg hu.1.le _) (Real.exp_pos _).le

theorem M_decr (s : ℕ) : M (s+6) ≤ M s := by
  refine setIntegral_mono_on (unitKernel_integrable _) (unitKernel_integrable _)
    measurableSet_Ioc ?_
  intro u hu
  exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hu.1.le hu.2 (by omega))
    (Real.exp_pos _).le

def B (s : ℕ) := Real.exp alpha * M s

theorem B_step (s : ℕ) : ((s:ℝ)+1) * B s = 1 + 4096*B (s+6) := by
  have h := Real.exp_add alpha (-alpha)
  rw [add_neg_cancel, Real.exp_zero] at h
  unfold B
  linarith [congrArg (Real.exp alpha * ·) (M_step s)]

theorem B_final {s : ℕ} (hs : 15000 ≤ s) : B s ∈ Icc (0:ℝ) 1 := by
  have hn : 0 ≤ B s := mul_nonneg (Real.exp_pos _).le (M_nonneg s)
  have h := mul_le_mul_of_nonneg_left (M_decr s) (Real.exp_pos alpha).le
  change B (s+6) ≤ B s at h
  have hs' : (15000:ℝ) ≤ s := by exact_mod_cast hs
  exact ⟨hn, by linarith [B_step s, mul_le_mul_of_nonneg_right hs' hn]⟩

end Susceptibility.Graph
