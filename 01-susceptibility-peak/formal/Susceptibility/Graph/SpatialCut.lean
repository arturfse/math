module

public import Susceptibility.Graph.Substitution

/-!
The uniform spatial truncation in §5 for derivative orders zero through
three. The analytic tail is compared with a shifted exponential density.
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
namespace Susceptibility.Graph

theorem multiplier_bound {x z A : ℝ} (hA : 1 ≤ A) (hx : |x| ≤ 16*A)
    (hs : |score z x| ≤ 176*A) (d : ℕ) : |multiplierD d z x| ≤ 2^23 * A^3 := by
  have ha := zero_lt_one.trans_le hA
  have h2 := pow_le_pow_right₀ hA (show 2 ≤ 3 by decide)
  have h1 := le_self_pow₀ hA (show (3:ℕ) ≠ 0 by decide)
  have h3 := pow_le_pow_left₀ (abs_nonneg _) hs 3
  have h4 := pow_le_pow_left₀ (abs_nonneg _) hs 2
  have h5 := mul_le_mul hx hs (abs_nonneg _) (by positivity)
  unfold multiplierD
  split
  · rw [abs_one]
    linarith
  split
  · linarith
  split
  · refine (abs_sub _ _).trans ?_
    rw [abs_pow]
    linarith
  · refine (abs_sub _ _).trans ?_
    rw [abs_pow, abs_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 3)]
    linarith

theorem spatial_multiplier {u z a : ℝ} (hu : 0 ≤ u) (ha : 1 ≤ a)
    (hua : u ≤ a) (hz : |z| ≤ 3) (d : ℕ) :
    |multiplierD d z (spatial u)| ≤ 2^23 * a^12 := by
  have h1 := (pow_le_pow_left₀ hu hua 2).trans (pow_le_pow_right₀ ha (show 2 ≤ 4 by decide))
  have h2 := pow_le_pow_left₀ hu hua 4
  have hx : |spatial u| ≤ 16*a^4 := by
    unfold spatial
    rw [abs_of_nonneg (by positivity)]
    linarith
  have hs : |score z (spatial u)| ≤ 176*a^4 := by
    unfold score
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (spatial u)^2 / 2)]
    have ht := mul_le_mul hz hx (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 3)
    unfold spatial at *
    linarith
  rw [show (12:ℕ) = 4*3 by decide, pow_mul]
  exact multiplier_bound (one_le_pow₀ ha) hx hs d

theorem kernel_difference (u z : ℝ) :
    kernel (spatial u) z = 512*u^6/3 + 2*u^2*(16*u^2-2*z)^2 := by
  unfold kernel spatial
  ring

theorem tail_exponent {u z : ℝ} (hu : 1 ≤ u) (hz : |z| ≤ 3) :
    512*u^6/3 - kernel (spatial u) z ≤ -200*u^6 := by
  have h : 10*u^2 ≤ 16*u^2-2*z := by
    linarith [(abs_le.mp hz).2, one_le_pow₀ (n := 2) hu]
  rw [kernel_difference]
  have h2 := pow_le_pow_left₀ (by positivity) h 2
  linarith [mul_le_mul_of_nonneg_left h2 (sq_nonneg u)]

theorem spatial_tail_bound {u z : ℝ} (hu : 1 ≤ u) (hz : |z| ≤ 3) (d : ℕ) :
    |density d z u| ≤ 2^42 * Real.exp (-199) * Real.exp (-u) := by
  have hu' := zero_lt_one.trans_le hu
  have hψ := zero_lt_one.trans_le (psi_ge_one convergence (show 0 ≤ 64*u^3 by positivity))
  have hm := spatial_multiplier hu'.le hu le_rfl hz d
  have hc : 4*(1+2^16*u^8) ≤ 2^19*u^8 := by linarith [one_le_pow₀ (n := 8) hu]
  have hp := (psi_spatial hu'.le).trans (mul_le_mul_of_nonneg_right hc (by positivity))
  have he : u^20 * Real.exp (512*u^6/3 - kernel (spatial u) z) ≤
      Real.exp (-199) * Real.exp (-u) := by
    rw [← Real.exp_log (pow_pos hu' 20), ← Real.exp_add, ← Real.exp_add, Real.log_pow]
    apply Real.exp_le_exp.mpr
    push_cast
    linarith [tail_exponent hu hz, Real.log_le_sub_one_of_pos hu',
      le_self_pow₀ hu (show (6:ℕ) ≠ 0 by decide)]
  unfold density
  rw [abs_mul, abs_mul, abs_of_pos hψ, abs_of_pos (Real.exp_pos _)]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul hm hp hψ.le
    (by positivity)) (Real.exp_pos _).le).trans ?_
  rw [Real.exp_sub, div_eq_mul_inv, ← Real.exp_neg] at he
  linarith [mul_le_mul_of_nonneg_left he (show (0:ℝ) ≤ 2^42 by positivity)]

theorem spatial_constant : (2:ℝ)^42 * Real.exp (-199) ≤ 1 / 2^180 := by
  have H := pow_le_pow_left₀ (by norm_num) exp_lower.le 199
  rw [← Real.exp_natCast_mul, Nat.cast_ofNat, mul_one] at H
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos _) (by positivity)]
  linarith

theorem spatial_tail {d : ℕ} (hd : d < 4) {z : ℝ} (hz : |z| ≤ 3) :
    |∫ u in Ioi (1:ℝ), density d z u| ≤ 1 / 2^180 := by
  have hi := (spatial_integral hd z).integrable.mono_set (Ioi_subset_Ioi zero_le_one)
  have he : IntegrableOn (fun u : ℝ => Real.exp (-u)) (Ioi 1) := by
    exact integrableOn_exp_neg_Ioi _
  refine (abs_integral_le_integral_abs).trans ?_
  refine (integral_mono_ae hi.abs (he.const_mul (2^42*Real.exp (-199))) ?_).trans ?_
  · filter_upwards [ae_restrict_mem (measurableSet_Ioi (a := (1:ℝ)))] with u hu
    exact spatial_tail_bound (le_of_lt hu) hz d
  · rw [integral_const_mul, integral_exp_neg_Ioi]
    exact (mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr (by norm_num))).trans
      spatial_constant

theorem spatial_cutoff {d : ℕ} (hd : d < 4) {z : ℝ} (hz : |z| ≤ 3) :
    |phiD d z - ∫ u in Ioc (0:ℝ) 1, density d z u| ≤ 1 / 2^180 := by
  obtain ⟨hi, he⟩ := spatial_integral hd z
  have heq : Ioc (0:ℝ) 1 ∪ Ioi 1 = Ioi 0 := by
    ext x
    simp only [mem_union, mem_Ioc, mem_Ioi]
    constructor
    · rintro (h|h)
      · exact h.1
      · exact zero_lt_one.trans h
    · intro hx
      rcases le_or_gt x 1 with h|h
      · exact Or.inl ⟨hx,h⟩
      · exact Or.inr h
  have hdj : Disjoint (Ioc (0:ℝ) 1) (Ioi 1) :=
    Set.disjoint_left.mpr fun _ hx hx' => hx.2.not_gt hx'
  rw [← he, ← heq, setIntegral_union hdj measurableSet_Ioi
    (hi.mono_set Ioc_subset_Ioi_self) (hi.mono_set (Ioi_subset_Ioi zero_le_one)),
    add_sub_cancel_left]
  exact spatial_tail hd hz

end Susceptibility.Graph
