module

public import Susceptibility.Graph.Ratios
public import Susceptibility.Graph.Remainder

/-!
The upper estimate on the signed remainder coefficients from §3.
-/

@[expose] public section
noncomputable section
namespace Susceptibility.Graph

theorem ratio_product {x : ℝ} (hx : 2 ≤ x) :
    6 * (x-2/(x+2)) *
      ((3*(x+1)/4+5/(8*(x+2))) * (3*x/4+5/(8*(x+1)))) ≤
      ((3*x-1)/2+2) * (((3*x-1)/2+1) * ((3*x-1)/2)) := by
  obtain ⟨y,hy,rfl⟩ := exists_nonneg_add_of_le hx
  field_simp
  apply sub_nonneg.mp
  ring_nf
  positivity

theorem ratio_exchange {m : ℕ} (hm : 2 ≤ m) :
    6 * ((m:ℝ)-2/(m+2)) * takacs (m+2) ≤
      ((3*(m:ℝ)-1)/2+2) * (((3*(m:ℝ)-1)/2+1) * ((3*(m:ℝ)-1)/2)) * takacs m := by
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have h := ratio_upper (show 1 ≤ m by omega)
  have h' := ratio_upper (show 1 ≤ m+1 by omega)
  unfold RatioBound at h h'
  push_cast at h'
  rw [show (m : ℝ)+1+1 = m+2 by ring] at h'
  have hu := h'.trans (mul_le_mul_of_nonneg_left h (by positivity))
  rw [← mul_assoc] at hu
  have h0 : 0 ≤ (m : ℝ)-2/(m+2) := by
    rw [sub_nonneg, div_le_iff₀ (by positivity)]
    nlinarith
  refine (mul_le_mul_of_nonneg_left hu (mul_nonneg (by norm_num) h0)).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (ratio_product hm') (takacs_pos (by omega)).le

theorem weight_two_reverse {m : ℕ} (hm : 2 ≤ m) :
    ((m:ℝ)-2/(m+2)) * weight (m+2) ≤ weight m / 12 := by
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
  change _ ≤ 4 * _ * _ * takacs m / Real.Gamma a / 12
  generalize he : (m:ℝ)-2/(m+2) = c
  have hr := ratio_exchange hm
  rw [he] at hr
  field_simp
  unfold a
  linarith

theorem coefficient_bound : CoefficientBound := by
  intro k
  have H := weight_two_reverse (show 2 ≤ k+2 by omega)
  push_cast at H
  rw [show (k : ℝ)+2+2 = k+4 by ring] at H
  unfold residualCoefficient
  linarith

end Susceptibility.Graph
