module

public import Susceptibility.Graph.Shape
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Topology.UniformSpace.UniformConvergence
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.LinearCombination

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Susceptibility.Graph

/-- The two endpoints may occur in either order, or coincide. -/
theorem divided_difference (w : ℝ → ℝ) (x y : ℝ)
    (hw : DifferentiableOn ℝ w (uIcc x y)) :
    ∃ c ∈ uIcc x y, w y - w x = (y - x) * deriv w c := by
  rcases lt_trichotomy x y with h | h | h
  · rw [uIcc_of_le h.le] at hw ⊢
    obtain ⟨c, hc, he⟩ := exists_deriv_eq_slope w h hw.continuousOn
      (hw.mono Ioo_subset_Icc_self)
    exact ⟨c, Ioo_subset_Icc_self hc, by rw [he, mul_div_cancel₀ _ (sub_ne_zero.mpr h.ne')]⟩
  · subst y
    exact ⟨x, left_mem_uIcc, by simp⟩
  · rw [uIcc_of_ge h.le] at hw ⊢
    obtain ⟨c, hc, he⟩ := exists_deriv_eq_slope w h hw.continuousOn
      (hw.mono Ioo_subset_Icc_self)
    refine ⟨c, Ioo_subset_Icc_self hc, ?_⟩
    rw [he, ← neg_sub x y]
    rw [neg_mul, mul_div_cancel₀ _ (sub_ne_zero.mpr h.ne'), neg_sub]

end Susceptibility.Graph
