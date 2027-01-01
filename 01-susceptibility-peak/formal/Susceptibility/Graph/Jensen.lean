module

public import Susceptibility.Graph.LeftTail

/-!
The lower exponential estimate used in the negative tail follows here
directly from the recurrence. No excursion probability space is needed.
-/

@[expose] public section
noncomputable section
namespace Susceptibility.Graph

theorem takacs_lower {m : ℕ} (hm : 1 ≤ m) :
    (3 * ((m : ℝ)+1) / 4) * takacs (m+1) ≤ takacs (m+2) := by
  have hsub : ({1,m+1} : Finset ℕ) ⊆ Finset.Icc 1 (m+1) := by
    intro j hj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    rw [Finset.mem_Icc]
    omega
  have he := Finset.sum_le_sum_of_subset_of_nonneg
    (f := fun j => takacs j * takacs (m+2-j)) hsub (by
      intro j hj _
      have h := Finset.mem_Icc.mp hj
      exact (mul_pos (takacs_pos (by omega)) (takacs_pos (by omega))).le)
  rw [Finset.sum_pair (by omega : 1 ≠ m+1), takacs_one,
    show m+2-1 = m+1 by omega, show m+2-(m+1) = 1 by omega, takacs_one] at he
  rw [takacs_rec (show 0 < m+2 by omega), show m+2-1 = m+1 by omega]
  push_cast
  linarith

theorem takacs_lower_two {m : ℕ} (hm : 2 ≤ m) :
    (9 * m * ((m : ℝ)+1) / 16) * takacs m ≤ takacs (m+2) := by
  have h1 := takacs_lower (show 1 ≤ m-1 by omega)
  rw [show m-1+1 = m by omega, Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one] at h1
  rw [show m-1+2 = m+1 by omega] at h1
  refine le_trans ?_ (takacs_lower (show 1 ≤ m by omega))
  linarith [mul_le_mul_of_nonneg_left h1 (show 0 ≤ 3 * ((m : ℝ)+1) / 4 by positivity)]

theorem weight_two_step {m : ℕ} (hm : 2 ≤ m) :
    weight m ≤ 12 * m * weight (m+2) := by
  have hmr : (2 : ℝ) ≤ m := by exact_mod_cast hm
  let a := (3 * (m : ℝ) - 1) / 2
  have ha : 0 < a := by unfold a; linarith
  have hg := Real.Gamma_pos_of_pos ha
  have hgamma : Real.Gamma ((3 * ((m : ℝ)+2) - 1) / 2) =
      (a+2) * ((a+1) * (a * Real.Gamma a)) := by
    rw [show (3 * ((m : ℝ)+2) - 1) / 2 = (a+1+1)+1 by unfold a; ring,
      Real.Gamma_add_one (by positivity), Real.Gamma_add_one (by positivity),
      Real.Gamma_add_one ha.ne']
    ring
  have hp : (2 : ℝ) ^ (-((m : ℝ)+2) / 2) = 2 ^ (-(m : ℝ)/2) / 2 := by
    rw [show -((m : ℝ)+2) / 2 = -(m : ℝ)/2 - 1 by ring,
      Real.rpow_sub (by norm_num), Real.rpow_one]
  unfold weight
  rw [ite_eq_right (by omega : m ≠ 0), ite_eq_right (by omega : m+2 ≠ 0)]
  push_cast
  rw [hgamma, hp]
  change 4 * _ * _ * takacs m / Real.Gamma a ≤ _
  field_simp
  unfold a
  nlinarith [takacs_lower_two hm, takacs_pos (show 0 < m by omega)]

theorem takacs_two : takacs 2 = 5/64 := by
  rw [takacs_rec (by decide : 0 < 2)]
  norm_num [takacs_one]

theorem takacs_three : takacs 3 = 15/128 := by
  rw [takacs_rec (by decide : 0 < 3)]
  rw [show Finset.Icc 1 (3-1 : ℕ) = {1,2} by decide]
  norm_num [Finset.sum_pair, takacs_one, takacs_two]

theorem area_mean_sq : areaMean^2 = Real.pi / 8 := by
  unfold areaMean
  rw [div_pow, Real.sq_sqrt (by positivity)]
  ring

theorem area_mean_pos : 0 < areaMean := by unfold areaMean; positivity

theorem weight_one : weight 1 = areaMean := by
  have he : (2 : ℝ) ^ (-(1/2) : ℝ) = (Real.sqrt 2)⁻¹ := by
    rw [Real.rpow_neg (by norm_num), Real.sqrt_eq_rpow]
  unfold weight areaMean
  norm_num [he, takacs_one, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
  field_simp
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

theorem weight_two : weight 2 = 5/24 := by
  have hg : Real.Gamma (5/2) = 3 * Real.sqrt Real.pi / 4 := by
    rw [show (5/2 : ℝ) = 1/2+1+1 by norm_num,
      Real.Gamma_add_one (by norm_num), Real.Gamma_add_one (by norm_num),
      Real.Gamma_one_half_eq]
    ring
  unfold weight
  norm_num [takacs_two, Real.rpow_neg_one, hg]
  field_simp
  ring

theorem weight_three : weight 3 = 5 * areaMean / 64 := by
  rw [← weight_one]
  have he : (2 : ℝ) ^ (-(3/2) : ℝ) = 2 ^ (-(1/2) : ℝ) / 2 := by
    rw [show (-(3/2) : ℝ) = -(1/2) - 1 by norm_num, Real.rpow_sub (by norm_num), Real.rpow_one]
  unfold weight
  norm_num [he, takacs_three, takacs_one]
  ring

theorem exp_weight_step (m : ℕ) :
    areaMean^2 * weight m ≤ ((m : ℝ)+1) * ((m : ℝ)+2) * weight (m+2) := by
  have ha := area_mean_sq
  by_cases hm : 2 ≤ m
  · have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
    have H := weight_two_step hm
    have h1 : areaMean^2 ≤ 1/2 := by linarith [Real.pi_lt_four]
    have h2 : (1/2) * (12 * (m : ℝ)) ≤ ((m : ℝ)+1) * ((m : ℝ)+2) := by
      nlinarith
    calc
      _ ≤ (1/2) * weight m := mul_le_mul_of_nonneg_right h1 (weight_pos _).le
      _ ≤ (1/2) * (12 * m * weight (m+2)) := by gcongr
      _ ≤ _ := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right h2 (weight_pos _).le
  have hm' : m = 0 ∨ m = 1 := by omega
  rcases hm' with h|h <;> subst m
  · rw [show weight 0 = 1 by simp [weight], weight_two]
    push_cast
    linarith [Real.pi_lt_d2]
  · rw [weight_one, weight_three]
    push_cast
    have H : areaMean^2 ≤ 15/32 := by linarith [Real.pi_lt_d2]
    linarith [mul_le_mul_of_nonneg_right H area_mean_pos.le]

theorem exp_weight (m : ℕ) : areaMean^m / m.factorial ≤ weight m := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    match m with
    | 0 => norm_num [weight]
    | 1 => norm_num [weight_one]
    | k + 2 =>
      have h := ih k (by omega)
      have h2 := (mul_le_mul_of_nonneg_left h (sq_nonneg areaMean)).trans (exp_weight_step k)
      rw [← mul_div_assoc, div_le_iff₀ (by exact_mod_cast Nat.factorial_pos k : (0 : ℝ) < k.factorial)] at h2
      rw [div_le_iff₀ (by exact_mod_cast Nat.factorial_pos (k+2) : (0 : ℝ) < (k+2).factorial),
        pow_add, Nat.factorial_succ, Nat.factorial_succ]
      push_cast
      linarith

theorem jensen : Jensen := by
  intro t ht
  rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  refine Summable.tsum_le_tsum ?_ (Real.summable_pow_div_factorial _) (series_summable ht)
  intro n
  rw [mul_pow, mul_div_right_comm]
  exact mul_le_mul_of_nonneg_right (exp_weight _) (pow_nonneg ht _)

end Susceptibility.Graph
