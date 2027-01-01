module

public import Susceptibility.Graph.Article

/-!
Comparison with the moment notation in §§2–3 of the paper. The analytic
sequence is fixed by the Takács recurrence. For a supplied sequence of
moments the normalization in §3 is an explicit hypothesis.
-/

@[expose] public section
noncomputable section
open Set MeasureTheory
namespace Susceptibility.Graph

def profileOfMoments (m : ℕ → ℝ) (z : ℝ) :=
  ∫ x in Ioi (0:ℝ), x^(-(1/2:ℝ)) *
    (∑' j, (m j / j.factorial) * (x^(3/2:ℝ))^j) *
    Real.exp (-(x^3/6-z*x^2/2+z^2*x/2)) / Real.sqrt (2*Real.pi)

/-- Formula (w) includes j = 0, where our definition sets the weight to one. -/
theorem weight_formula (j : ℕ) :
    weight j = 4 * Real.sqrt Real.pi * (2:ℝ)^(-(j:ℝ)/2) * takacs j /
      Real.Gamma ((3*(j:ℝ)-1)/2) := by
  by_cases hj : j = 0
  · subst j
    have hg : Real.Gamma (-(1/2)) = -2 * Real.sqrt Real.pi := by
      have h := Real.Gamma_add_one (by norm_num : -(1/2:ℝ) ≠ 0)
      rw [show -(1/2:ℝ)+1 = 1/2 by norm_num, Real.Gamma_one_half_eq] at h
      linarith
    have hp : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    norm_num [weight, takacs_zero, hg]
    field_simp
    ring
  exact ite_eq_right hj

def MomentFormula (m : ℕ → ℝ) : Prop :=
  ∀ j : ℕ, m j / j.factorial = 4 * Real.sqrt Real.pi *
    (2:ℝ)^(-(j:ℝ)/2) * takacs j / Real.Gamma ((3*(j:ℝ)-1)/2)

theorem profileOfMoments_eq {m : ℕ → ℝ} (hm : MomentFormula m) :
    profileOfMoments m = profile := by
  have he (j : ℕ) : m j / j.factorial = weight j := (hm j).trans (weight_formula j).symm
  unfold profileOfMoments
  simp_rw [he]
  rfl

/-- This transfer does not construct a Brownian excursion or derive its
moments. It makes the required identification of sequences explicit. -/
theorem theorem11_of_moments {m : ℕ → ℝ} (hm : MomentFormula m) :
    ∃ z, Peak (deriv (Real.log ∘ profileOfMoments m)) z ∧ z ∈ Ioo tightL tightU := by
  rw [profileOfMoments_eq hm]
  exact theorem11

end Susceptibility.Graph
