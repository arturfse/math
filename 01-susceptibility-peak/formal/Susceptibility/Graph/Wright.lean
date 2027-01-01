module

public import Susceptibility.Graph.PaperProfile

/-!
The function in Janson and Warnke (arXiv:1611.08549v1, equations (3.1)–(3.4)).
Their coefficients are Wright's constants. We define them independently by
the recursion in Janson's survey (arXiv:0704.2289v3, equations (21), (23)).
Our natural indices start at zero, so sigma m denotes σ_{m−1} and w m denotes
ρ_{m−1}. The proof of (37) below uses only the two recurrences.

The graph enumeration asymptotic (20) and the excursion interpretation (36)
in that survey are separate results and are not assumed or proved here.
-/

@[expose] public section
noncomputable section
namespace Susceptibility.Graph.Wright

open Finset

def sigmaStep (m : ℕ) (prev : ∀ i, i < m → ℝ) : ℝ :=
  if h : 0 < m then
    (3 * ((m:ℝ) - 2) + 2) / 2 * prev (m-1) (by omega) +
      ∑ i ∈ (Icc 1 (m-1)).attach,
        prev i.val (by have := mem_Icc.mp i.property; omega) *
        prev (m-i.val) (by have := mem_Icc.mp i.property; omega)
  else -(1 / 2)

def sigma : ℕ → ℝ := Nat.strongRec (motive := fun _ => ℝ) sigmaStep

theorem sigma_zero : sigma 0 = -(1/2) := by
  unfold sigma
  rw [Nat.strongRec_eq]
  simp [sigmaStep]

theorem sigma_rec {m : ℕ} (hm : 0 < m) :
    sigma m = (3 * ((m:ℝ) - 2) + 2) / 2 * sigma (m-1) +
      ∑ i ∈ Icc 1 (m-1), sigma i * sigma (m-i) := by
  unfold sigma
  rw [Nat.strongRec_eq]
  unfold sigmaStep
  rw [dite_eq_left hm]
  exact congrArg (_ + ·) (sum_attach _ (fun i => sigma i * sigma (m-i)))

/-- The case k = −1 of (23) has an empty sum. -/
theorem sigma_one : sigma 1 = 1/4 := by
  rw [sigma_rec (by decide : 0 < 1)]
  norm_num [sigma_zero]

/-- Equation (23) in the survey's summation index for k ≥ 0. -/
theorem wright_rec (k : ℕ) :
    sigma (k+2) = (3*(k:ℝ)+2)/2 * sigma (k+1) +
      ∑ j ∈ range (k+1), sigma (j+1) * sigma (k-j+1) := by
  have he : Icc 1 (k+2-1) = Ico 1 (k+2) := by ext i; simp; omega
  rw [sigma_rec (show 0 < k+2 by omega), he, sum_Ico_eq_sum_range,
    show k+2-1 = k+1 by omega, Nat.cast_add, Nat.cast_ofNat, add_sub_cancel_right]
  refine congrArg (_ + ·) (sum_congr rfl fun j hj => ?_)
  have := mem_range.mp hj
  rw [show k+2-(1+j) = k-j+1 by omega, add_comm 1 j]

/-- Equation (37), by induction on the recurrence with all powers of two explicit. -/
theorem sigma_eq (m : ℕ) : sigma m = (2:ℝ)^m * takacs m := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    by_cases hz : m = 0
    · subst m
      simp [sigma_zero, takacs_zero]
    have hm := Nat.pos_of_ne_zero hz
    rw [sigma_rec hm, ih (m-1) (by omega), takacs_rec hm, mul_add, mul_sum]
    congr 1
    · have h : (2:ℝ)^m = 2^(m-1) * 2 := by
        rw [← pow_succ, Nat.sub_add_cancel hm]
      rw [h]
      ring
    · refine sum_congr rfl fun i hi => ?_
      have := mem_Icc.mp hi
      rw [ih i (by omega), ih (m-i) (by omega),
        mul_mul_mul_comm, ← pow_add, Nat.add_sub_of_le (by omega)]

/-- Equation (21) with k = m−1, evaluated in ℝ even when m = 0. -/
def w (m : ℕ) : ℝ :=
  (2:ℝ)^((1-3*((m:ℝ)-1))/2) * Real.sqrt Real.pi /
    Real.Gamma (3*((m:ℝ)-1)/2+1) * sigma m

theorem w_eq_weight (m : ℕ) : w m = weight m := by
  have hp : (2:ℝ)^((1-3*((m:ℝ)-1))/2) * 2^m = 4 * 2^(-(m:ℝ)/2) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add (by norm_num),
      show (1-3*((m:ℝ)-1))/2 + m = (↑(2:ℕ):ℝ) + -(m:ℝ)/2 by push_cast; ring,
      Real.rpow_add (by norm_num), Real.rpow_natCast]
    norm_num
  rw [w, weight_formula, sigma_eq,
    show 3*((m:ℝ)-1)/2+1 = (3*(m:ℝ)-1)/2 by ring]
  calc
    _ = ((2:ℝ)^((1-3*((m:ℝ)-1))/2) * 2^m) * Real.sqrt Real.pi * takacs m /
        Real.Gamma ((3*(m:ℝ)-1)/2) := by ring
    _ = _ := by rw [hp]; ring

open Set MeasureTheory

/-- Janson and Warnke (3.2). -/
def F (x z : ℝ) := ((x-z)^3 + z^3)/6

/-- Janson and Warnke (3.1), with z the window parameter. -/
def intensity (z x : ℝ) :=
  (2 * Real.pi)^(-(1/2:ℝ)) * x^(-(5/2:ℝ)) * Real.exp (-F x z) *
    (∑' j : ℕ, w j * x^(3*(j:ℝ)/2))

/-- The second moment in (3.4). -/
def f (z : ℝ) := ∫ x in Ioi (0:ℝ), x^2 * intensity z x

theorem series_eq {x : ℝ} (hx : 0 < x) :
    (fun j : ℕ => w j * x^(3*(j:ℝ)/2)) =
    (fun j : ℕ => weight j * (x^(3/2:ℝ))^j) := by
  funext j
  rw [w_eq_weight, ← Real.rpow_mul_natCast hx.le, show 3*(j:ℝ)/2 = (3/2)*j by ring]

theorem summable {x : ℝ} (hx : 0 < x) :
    Summable (fun j : ℕ => w j * x^(3*(j:ℝ)/2)) := by
  rw [series_eq hx]
  exact series_summable (Real.rpow_nonneg hx.le _)

theorem second_moment_eq (z : ℝ) {x : ℝ} (hx : 0 < x) :
    x^2 * intensity z x = integrand z x := by
  have he : F x z = kernel x z := by unfold F kernel; ring
  have hp : x^2 * x^(-(5/2:ℝ)) = x^(-(1/2:ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hx]
    norm_num
  have hs : (2 * Real.pi)^(-(1/2:ℝ)) = (Real.sqrt (2*Real.pi))⁻¹ := by
    rw [Real.rpow_neg (by positivity), Real.sqrt_eq_rpow]
  unfold intensity integrand psi
  rw [he, hs, ← hp, series_eq hx]
  ring

theorem integrable (z : ℝ) : IntegrableOn (fun x => x^2 * intensity z x) (Ioi 0) :=
  (integrand_integrable z).congr_fun (fun _ hx => (second_moment_eq z hx).symm)
    measurableSet_Ioi

theorem f_eq_profile : f = profile := by
  funext z
  exact setIntegral_congr_fun measurableSet_Ioi fun _ hx => second_moment_eq z hx

theorem theorem11 :
    ∃ z, Peak (deriv (Real.log ∘ f)) z ∧ z ∈ Ioo tightL tightU := by
  rw [f_eq_profile]
  exact Susceptibility.Graph.theorem11

/-- The questions and the conjecture immediately following Theorem 1.3
in Janson and Warnke. The function grows strictly up to its unique maximum
and falls strictly afterwards. -/
theorem answer :
    ∃ z, 1 < z ∧ StrictMonoOn (deriv (Real.log ∘ f)) (Iic z) ∧
      StrictAntiOn (deriv (Real.log ∘ f)) (Ici z) ∧
      ∀ x, x ≠ z → deriv (Real.log ∘ f) x < deriv (Real.log ∘ f) z := by
  obtain ⟨z, hp, _⟩ := theorem11
  have hc : Continuous (deriv (Real.log ∘ f)) := by
    rw [f_eq_profile, ← growth_log]
    exact profile_regular.second.continuous.div profile_regular.first.continuous
      (fun x => (profile_positive x).ne')
  refine ⟨z, lt_trans (by norm_num [lower]) hp.bracket.1, ?_, ?_, hp.maximum⟩
  · exact strictMonoOn_of_deriv_pos (convex_Iic z) hc.continuousOn
      (by rw [interior_Iic]; exact hp.left)
  · exact strictAntiOn_of_deriv_neg (convex_Ici z) hc.continuousOn
      (by rw [interior_Ici]; exact hp.right)

end Susceptibility.Graph.Wright
