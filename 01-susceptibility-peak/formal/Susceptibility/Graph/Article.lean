module

public import Susceptibility.Graph.Compare
public import Susceptibility.Graph.Identity

/-!
Theorem 1.1 for the integral defined by the Takács recurrence.
-/

@[expose] public section
noncomputable section
open Set
namespace Susceptibility.Graph

theorem phi_regular (h : ThreeDerivatives profile) : ThreeDerivatives phi := by
  unfold phi
  refine ⟨(differentiable_const _).mul h.first, ?_, ?_⟩
  · rw [scalar_deriv h.first]
    exact (differentiable_const _).mul h.second
  · rw [scalar_deriv h.first, scalar_deriv h.second]
    exact (differentiable_const _).mul h.third

theorem phi_growth (h : ThreeDerivatives profile) : growth phi = growth profile := by
  funext x
  unfold growth phi
  rw [scalar_deriv h.first]
  exact mul_div_mul_left _ _ (by positivity)

/-- The compact interval tests, including the comparison of the integral
with the concrete polynomial through the third derivative. -/
theorem certified_compact : CompactTests (value certifiedPolynomial) :=
  checked_compact (approximation_from_error (uniform_error
    (truncated_error Expansion.weighted_error)))

theorem numerator_decreases (hf : ThreeDerivatives phi)
    (hs : ∀ x ∈ Icc (7/8 : ℝ) (9/8), deriv (numerator phi) x < 0) :
    StrictAntiOn (numerator phi) (Icc (7/8 : ℝ) (9/8)) := by
  have hc : Continuous (numerator phi) :=
    (hf.first.continuous.mul hf.third.continuous).sub (hf.second.continuous.pow 2)
  exact strictAntiOn_of_deriv_neg (convex_Icc _ _) hc.continuousOn
    (by rw [interior_Icc]; exact fun x hx => hs x (Ioo_subset_Icc_self hx))

theorem profile_regular : ThreeDerivatives profile := by
  rw [profile_eq_moment]
  exact ⟨moment_diff 0, moment_diff_two 0, moment_diff_three 0⟩

/-- The peak and bounds on its height. -/
theorem shape :
    ∃ z, Peak (growth profile) z ∧ z ∈ Ioo tightL tightU ∧
      0 < growth profile z ∧ growth profile z < profile z := by
  have h3 := third_moment
  have hr := profile_regular
  have ht := certified_compact
  have hf := phi_regular hr
  have hp : ∀ x, 0 < phi x :=
    fun x => mul_pos (by positivity) (profile_positive x)
  obtain ⟨hl, hs, hu, hlo, hhi⟩ := ht.signs hf (poly_smooth _)
  have hanti := numerator_decreases hf hs
  have hxl : 0 < numerator phi lower :=
    hlo.trans (hanti (by norm_num [lower]) (by norm_num [tightL])
      (by norm_num [lower, tightL]))
  have hxu : numerator phi upper < 0 :=
    (hanti (by norm_num [tightU]) (by norm_num [upper])
      (by norm_num [tightU, upper])).trans hhi
  obtain ⟨z, hz⟩ := shape_of_estimates hf.first hf.second hf.third hp hl hs hu hxl hxu
    (by rw [phi_growth hr]; exact negative_tail h3 jensen)
    (by rw [phi_growth hr]
        exact positive_tail (remainder_from_inputs coefficient_bound integration_by_parts) h3 ht.atThree)
  have hleft : 0 < deriv (growth phi) tightL := by
    rw [growth_deriv hf.first hf.second hp]
    exact div_pos hlo (pow_pos (hp _) 2)
  have hright : deriv (growth phi) tightU < 0 := by
    rw [growth_deriv hf.first hf.second hp]
    exact div_neg_of_neg_of_pos hhi (pow_pos (hp _) 2)
  have hb : z ∈ Ioo tightL tightU := by
    constructor
    · rcases lt_trichotomy tightL z with h' | h' | h'
      · exact h'
      · subst z; exact False.elim (hleft.ne' hz.critical)
      · exact False.elim ((hz.right _ h').not_ge hleft.le)
    · rcases lt_trichotomy z tightU with h' | h' | h'
      · exact h'
      · subst z; exact False.elim (hright.ne hz.critical)
      · exact False.elim ((hz.left _ h').not_ge hright.le)
  rw [← phi_growth hr]
  exact ⟨z, hz, hb, ht.range z (Ioo_subset_Icc_self hb)⟩

theorem growth_log : growth profile = deriv (Real.log ∘ profile) := by
  funext z
  exact ((profile_regular.first z).hasDerivAt.log (profile_positive z).ne').deriv.symm

/-- Theorem 1.1 for the explicit integral with the logarithmic derivative
as in the paper. Peak includes the bracket printed in Theorem 1.1. -/
theorem theorem11 :
    ∃ z, Peak (deriv (Real.log ∘ profile)) z ∧ z ∈ Ioo tightL tightU := by
  obtain ⟨z,hp,hb,_⟩ := shape
  rw [← growth_log]
  exact ⟨z,hp,hb⟩

end Susceptibility.Graph
