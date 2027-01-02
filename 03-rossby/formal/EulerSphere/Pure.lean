module

public import EulerSphere.Counterexample

@[expose] public section

/-!
# The exceptional state is a rearrangement of the pure harmonic `2 cos²θ cos 2φ`

Both functions satisfy `(4m² - 1) ∫ F^m = 16 (m - 1)² ∫ F^(m-2)` and have mean zero.
-/

open MeasureTheory MvPolynomial

noncomputable section
namespace EulerSphere

def cp : R := X 0 ^ 2 - X 1 ^ 2
def GG : R := C 2 * cp

theorem G1 {x y z : ℝ} (h : x ^ 2 + y ^ 2 + z ^ 2 = 1) :
    eval ![x, y, z] (Gam GG (X 2) * (C 8 * X 2) + Gam GG cp * (C (-4) * cp)) =
      eval ![x, y, z] (4 * GG * (GG ^ 2 - 4)) := by
  simp only [GG, cp]
  evalgen
  norm_num
  linear_combination ((32)*y^4 + (-32)*x^4 + (32)*y^2 + (-32)*x^2) * h

theorem G2 {x y z : ℝ} (h : x ^ 2 + y ^ 2 + z ^ 2 = 1) :
    eval ![x, y, z] (dv (X 2) (C 8 * X 2) + dv cp (C (-4) * cp) + Gam GG cp * C (-1)) =
      eval ![x, y, z] (12 * GG ^ 2 - 16) := by
  simp only [GG, cp]
  evalgen
  norm_num
  linear_combination ((-24)*y^2 + (-24)*x^2 + (-16)) * h

theorem G3 {x y z : ℝ} (h : x ^ 2 + y ^ 2 + z ^ 2 = 1) :
    eval ![x, y, z] (dv cp (C (-1))) = eval ![x, y, z] (3 * GG) := by
  simp only [GG, cp]
  evalgen
  norm_num
  linear_combination (0) * h

theorem I_GG : I GG = 0 := by
  have h : I (dv cp (C (-1))) = I (C 3 * GG) := I_congr fun x y z h => by
    rw [G3 h]; simp
  rw [I_dv, I_C_mul] at h
  linarith

theorem recurrence_pure (k : ℕ) :
    (2 * (k:ℝ) + 3) * (2 * k + 5) * I (GG ^ (k + 2)) = 16 * ((k:ℝ) + 1) ^ 2 * I (GG ^ k) := by
  have key : I (dv cp (GG ^ (k + 1) * C (-1))
      + C ((k:ℝ) + 1) * (dv (X 2) (GG ^ k * (C 8 * X 2)) + dv cp (GG ^ k * (C (-4) * cp)))) = 0 := by
    rw [map_add, I_C_mul, map_add, I_dv, I_dv, I_dv]; ring
  have he : I (dv cp (GG ^ (k + 1) * C (-1))
      + C ((k:ℝ) + 1) * (dv (X 2) (GG ^ k * (C 8 * X 2)) + dv cp (GG ^ k * (C (-4) * cp)))) =
      I (C ((2 * (k:ℝ) + 3) * (2 * k + 5)) * GG ^ (k + 2) - C (16 * ((k:ℝ) + 1) ^ 2) * GG ^ k) := by
    apply I_congr
    intro x y z h
    have t1 := G1 h
    have t2 := G2 h
    have t3 := G3 h
    cases k with
    | zero =>
      simp only [dv_pow, pow_zero, one_mul, map_add, map_sub, map_mul, map_pow, map_one,
        map_ofNat, mul_zero, Nat.cast_zero, zero_add] at t1 t2 t3 ⊢
      generalize eval ![x, y, z] GG = f at *
      linear_combination t2 + f * t3
    | succ n =>
      simp only [dv_pow, map_add, map_sub, map_mul, map_pow, map_one,
        map_natCast, map_ofNat, Nat.cast_add, Nat.cast_one] at t1 t2 t3 ⊢
      generalize eval ![x, y, z] GG = f at *
      linear_combination (((n:ℝ) + 2) * (n + 1) * f ^ n) * t1 + ((n:ℝ) + 2) * f ^ (n + 1) * t2
        + f ^ (n + 2) * t3
  rw [he, map_sub, I_C_mul, I_C_mul] at key
  linarith

theorem I_eq (n : ℕ) : I (FF ^ n) = I (GG ^ n) := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => rw [pow_one, pow_one, I_FF, I_GG]
  | more n ih _ =>
    have h1 := recurrence n
    have h2 := recurrence_pure n
    rw [ih, ← h2] at h1
    exact mul_left_cancel₀ (by positivity) h1

/-- `sin θ + W` is a rearrangement of `2 cos²θ cos 2φ ∈ 𝔼₂`. -/
theorem special_rearrangement_pure :
    Rearrangement (wave 1 special) (wave 0 ⟨0, 0, 0, 2, 0⟩) := by
  have hg : wave 0 ⟨0, 0, 0, 2, 0⟩ = value GG := by
    funext u; simp [wave, harmonic, value, GG, cp]
  have hf : wave 1 special = value FF := by funext u; rw [value_FF]
  rw [hg, hf]
  apply rearrangement_of_moments (value_continuous _) (value_continuous _)
  intro n
  have h := I_eq n
  rw [I_def, I_def] at h
  simpa [value] using h

end EulerSphere
