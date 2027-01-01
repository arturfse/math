module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity

/-!
The calculus argument at the end of §5 of the random graph paper.
The test function is arbitrary. No estimates about the excursion integral
or its polynomial approximation are built into its definition.
-/

@[expose] public section
noncomputable section
open Set
namespace Susceptibility.Graph

def growth (f : ℝ → ℝ) (x : ℝ) : ℝ := deriv f x / f x

def numerator (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  f x * deriv (deriv f) x - deriv f x ^ 2

def lower : ℝ := 1008817680289224 / 1000000000000000
def upper : ℝ := 1008817680289225 / 1000000000000000

/-- All the conclusions of the shape theorem, for a specified growth function. -/
structure Peak (g : ℝ → ℝ) (z : ℝ) : Prop where
  bracket : z ∈ Ioo lower upper
  critical : deriv g z = 0
  only : ∀ x, deriv g x = 0 → x = z
  left : ∀ x, x < z → 0 < deriv g x
  right : ∀ x, z < x → deriv g x < 0
  curvature : deriv (deriv g) z < 0
  maximum : ∀ x, x ≠ z → g x < g z

variable {f : ℝ → ℝ}

theorem growth_deriv (hf : Differentiable ℝ f) (hf' : Differentiable ℝ (deriv f))
    (hpos : ∀ x, 0 < f x) :
    deriv (growth f) = fun x => numerator f x / (f x) ^ 2 := by
  funext x
  unfold growth numerator
  rw [((hf' x).hasDerivAt.fun_div (hf x).hasDerivAt (hpos x).ne').deriv,
      mul_comm (deriv (deriv f) x), sq (deriv f x)]

theorem growth_curvature (hf : Differentiable ℝ f) (hf' : Differentiable ℝ (deriv f))
    (hpos : ∀ x, 0 < f x) {z : ℝ} (hz : numerator f z = 0)
    (hd : deriv (numerator f) z < 0) :
    deriv (deriv (growth f)) z < 0 := by
  have hn := differentiableAt_of_deriv_ne_zero hd.ne
  rw [growth_deriv hf hf' hpos]
  have hs : 0 < (f z)^2 := pow_pos (hpos z) 2
  have hdiv := hn.hasDerivAt.fun_div ((hf z).hasDerivAt.pow 2) hs.ne'
  change deriv (fun x => numerator f x / (f ^ 2) x) z < 0
  rw [hdiv.deriv, hz, zero_mul, sub_zero]
  exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hd hs) (pow_pos hs 2)

theorem strict_peak {g : ℝ → ℝ} {z : ℝ} (hc : Continuous g)
    (hl : ∀ x, x < z → 0 < deriv g x) (hr : ∀ x, z < x → deriv g x < 0) :
    ∀ x, x ≠ z → g x < g z := by
  have hm : StrictMonoOn g (Iic z) := strictMonoOn_of_deriv_pos (convex_Iic z)
    hc.continuousOn (by rw [interior_Iic]; exact hl)
  have ha : StrictAntiOn g (Ici z) := strictAntiOn_of_deriv_neg (convex_Ici z)
    hc.continuousOn (by rw [interior_Ici]; exact hr)
  intro x hx
  rcases lt_or_gt_of_ne hx with h | h
  · exact hm h.le le_rfl h
  · exact ha le_rfl h.le h

/-- Conditional reduction of Theorem 1.1. The hypotheses here are estimates
on the numerator and two quantitative tail bounds from the paper. -/
theorem shape_of_estimates
    (hf : Differentiable ℝ f) (hf' : Differentiable ℝ (deriv f))
    (hf'' : Differentiable ℝ (deriv (deriv f))) (hpos : ∀ x, 0 < f x)
    (hleft : ∀ x ∈ Icc (-3 : ℝ) 1, 0 < numerator f x)
    (hslope : ∀ x ∈ Icc (7/8 : ℝ) (9/8), deriv (numerator f) x < 0)
    (hright : ∀ x ∈ Icc (9/8 : ℝ) 3, numerator f x < 0)
    (hlo : 0 < numerator f lower) (hhi : numerator f upper < 0)
    (htailL : ∀ r : ℝ, 3 ≤ r → 241/972 < r^2 * deriv (growth f) (-r))
    (htailR : ∀ r : ℝ, 3 ≤ r → r^2 * deriv (growth f) r < -1/8) :
    ∃ z, Peak (growth f) z := by
  have hcont : Continuous (numerator f) :=
    (hf.continuous.mul hf''.continuous).sub (hf'.continuous.pow 2)
  have hdecr : StrictAntiOn (numerator f) (Icc (7/8 : ℝ) (9/8)) :=
    strictAntiOn_of_deriv_neg (convex_Icc _ _) hcont.continuousOn
      (by rw [interior_Icc]; exact fun x hx => hslope x (Ioo_subset_Icc_self hx))
  have hlu : lower ≤ upper := by norm_num [lower, upper]
  obtain ⟨z, hz, hz0⟩ := intermediate_value_Icc' hlu hcont.continuousOn
    (show (0 : ℝ) ∈ Icc (numerator f upper) (numerator f lower) from ⟨hhi.le, hlo.le⟩)
  have hzl : lower < z := hz.1.lt_of_ne (by rintro rfl; exact hlo.ne hz0.symm)
  have hzu : z < upper := hz.2.lt_of_ne (by rintro rfl; exact hhi.ne hz0)
  have hzl' : 1 < z := lt_trans (by norm_num [lower]) hzl
  have hzu' : z < 9/8 := lt_trans hzu (by norm_num [upper])
  have hz' : z ∈ Icc (7/8 : ℝ) (9/8) := ⟨by linarith, hzu'.le⟩
  have left : ∀ x, x < z → 0 < deriv (growth f) x := by
    intro x hx
    by_cases h : x < -3
    · have htail := htailL (-x) (by linarith)
      rw [neg_neg] at htail
      exact lt_of_mul_lt_mul_left (by rw [mul_zero]; linarith) (sq_nonneg (-x))
    rw [growth_deriv hf hf' hpos]
    refine div_pos ?_ (pow_pos (hpos x) 2)
    by_cases hx1 : x ≤ 1
    · exact hleft x ⟨le_of_not_gt h, hx1⟩
    rw [← hz0]
    exact hdecr ⟨by linarith, by linarith⟩ hz' hx
  have right : ∀ x, z < x → deriv (growth f) x < 0 := by
    intro x hx
    by_cases h : 3 < x
    · have htail := htailR x h.le
      exact lt_of_mul_lt_mul_left (by rw [mul_zero]; linarith) (sq_nonneg x)
    rw [growth_deriv hf hf' hpos]
    refine div_neg_of_neg_of_pos ?_ (pow_pos (hpos x) 2)
    by_cases hx1 : 9/8 ≤ x
    · exact hright x ⟨hx1, le_of_not_gt h⟩
    rw [← hz0]
    exact hdecr hz' ⟨by linarith, by linarith⟩ hx
  refine ⟨z, ⟨hzl, hzu⟩, ?_, ?_, left, right, growth_curvature hf hf' hpos hz0
    (hslope z hz'), strict_peak (hf'.continuous.div hf.continuous (fun x => (hpos x).ne'))
      left right⟩
  · simp only [growth_deriv hf hf' hpos, hz0, zero_div]
  · intro x hx
    exact le_antisymm (le_of_not_gt fun h => (right x h).ne hx)
      (le_of_not_gt fun h => (left x h).ne hx.symm)

end Susceptibility.Graph
