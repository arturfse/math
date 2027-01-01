module

public import Susceptibility.Graph.Shape
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
The moment recurrence of §3 and the integral of §2. Starting with the
recurrence defines a specific function. Identifying its coefficients
with the moments of a Brownian excursion is a separate mathematical step.
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
namespace Susceptibility.Graph

def takacsStep (n : ℕ) (prev : ∀ j, j < n → ℝ) : ℝ :=
  if h : 0 < n then
    (3 * (n : ℝ) - 4) / 4 * prev (n-1) (Nat.sub_lt h Nat.zero_lt_one) +
      ∑ j ∈ (Finset.Icc 1 (n-1)).attach,
        prev j.val (Nat.lt_of_le_of_lt (Finset.mem_Icc.mp j.property).2
          (Nat.sub_lt h Nat.zero_lt_one)) *
        prev (n - j.val) (Nat.sub_lt h (Finset.mem_Icc.mp j.property).1)
  else -(1 / 2)

def takacs : ℕ → ℝ := Nat.strongRec (motive := fun _ => ℝ) takacsStep

theorem takacs_zero : takacs 0 = -(1/2) := by
  unfold takacs
  rw [Nat.strongRec_eq]
  simp [takacsStep]

theorem takacs_rec {n : ℕ} (h : 0 < n) :
    takacs n = (3 * (n : ℝ) - 4) / 4 * takacs (n-1) +
      ∑ j ∈ Finset.Icc 1 (n-1), takacs j * takacs (n-j) := by
  unfold takacs
  rw [Nat.strongRec_eq]
  unfold takacsStep
  rw [dite_eq_left h]
  exact congrArg (_ + ·) (Finset.sum_attach _ (fun j => takacs j * takacs (n-j)))

theorem takacs_one : takacs 1 = 1/8 := by
  rw [takacs_rec (by decide : 0 < 1)]
  norm_num [takacs_zero]

theorem takacs_pos {n : ℕ} (hn : 0 < n) : 0 < takacs n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases h : n = 1
    · rw [h, takacs_one]
      norm_num
    have hn' : 2 ≤ n := by omega
    have hr : (2 : ℝ) ≤ n := by exact_mod_cast hn'
    rw [takacs_rec hn]
    refine add_pos_of_pos_of_nonneg (mul_pos (by linarith) (ih _ (by omega) (by omega))) ?_
    apply Finset.sum_nonneg
    intro j hj
    have := Finset.mem_Icc.mp hj
    exact (mul_pos (ih _ (by omega) (by omega)) (ih _ (by omega) (by omega))).le

def weight (j : ℕ) : ℝ :=
  if j = 0 then 1 else
    4 * Real.sqrt Real.pi * (2 : ℝ) ^ (-(j : ℝ) / 2) * takacs j /
      Real.Gamma ((3 * (j : ℝ) - 1) / 2)

theorem weight_pos (j : ℕ) : 0 < weight j := by
  unfold weight
  split
  · exact zero_lt_one
  · rename_i h
    have hj : 0 < j := Nat.pos_of_ne_zero h
    have hj' : (1 : ℝ) ≤ j := by exact_mod_cast hj
    have ht := takacs_pos hj
    exact div_pos (by positivity) (Real.Gamma_pos_of_pos (by linarith))

def psi (t : ℝ) : ℝ := ∑' j : ℕ, weight j * t^j

def kernel (x z : ℝ) : ℝ := x^3 / 6 - z * x^2 / 2 + z^2 * x / 2

def integrand (z x : ℝ) : ℝ :=
  x ^ (-(1/2 : ℝ)) * psi (x ^ (3/2 : ℝ)) * Real.exp (-kernel x z) /
    Real.sqrt (2 * Real.pi)

def profile (z : ℝ) := ∫ x in Ioi (0 : ℝ), integrand z x

def phi (z : ℝ) := (Real.sqrt (2 * Real.pi) / 8) * profile z

/-- The convergence obligations in the definitions of Ψ and f₂. -/
structure Convergence : Prop where
  series : ∀ t : ℝ, 0 ≤ t → Summable (fun j => weight j * t^j)
  integral : ∀ z, IntegrableOn (integrand z) (Ioi 0)

theorem psi_ge_one (h : Convergence) {t : ℝ} (ht : 0 ≤ t) : 1 ≤ psi t := by
  have H := (h.series t ht).le_tsum 0 fun j _ => mul_nonneg (weight_pos j).le (pow_nonneg ht j)
  rw [show weight 0 = 1 by simp [weight], pow_zero, mul_one] at H
  exact H

theorem integrand_pos (h : Convergence) (z : ℝ) {x : ℝ} (hx : 0 < x) :
    0 < integrand z x := by
  have ht := psi_ge_one h (Real.rpow_nonneg hx.le (3/2 : ℝ))
  have hs : 0 < psi (x ^ (3/2 : ℝ)) := lt_of_lt_of_le zero_lt_one ht
  unfold integrand
  positivity

theorem profile_pos (h : Convergence) (z : ℝ) : 0 < profile z := by
  have ha : 0 ≤ᵐ[volume.restrict (Ioi 0)] integrand z := by
    filter_upwards [ae_restrict_mem (measurableSet_Ioi (a := (0 : ℝ)))] with x hx
    exact (integrand_pos h z hx).le
  apply (setIntegral_pos_iff_support_of_nonneg_ae ha (h.integral z)).mpr
  have hm : 0 < volume (Ioi (0 : ℝ)) :=
    isOpen_Ioi.measure_pos volume ⟨1, zero_lt_one⟩
  exact hm.trans_le (measure_mono fun x hx => ⟨(integrand_pos h z hx).ne', hx⟩)

end Susceptibility.Graph
