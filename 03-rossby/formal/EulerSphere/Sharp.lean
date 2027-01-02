module

public import EulerSphere.Classification
public import EulerSphere.Pure

@[expose] public section

/-!
# The exceptional fibre has exactly two orbits, and order nine is needed
-/

open MeasureTheory MvPolynomial

noncomputable section
namespace EulerSphere

/-- For the exceptional state the intersection `𝓡 ∩ (α sin θ + 𝔼₂)` is the union of two orbits. -/
theorem exceptional_fibre {α : ℝ} (hα : α ≠ 0) (Z : Coeffs) :
    Rearrangement (wave α (special.smul α)) (wave α Z) ↔
      PolarCongruent (wave α (special.smul α)) (wave α Z) ∨
        PolarCongruent (wave α (special.smul (-α))) (wave α Z) := by
  rw [classification hα]
  constructor
  · rintro (h | ⟨t, rfl | rfl, h1, h2⟩)
    · exact Or.inl h
    · exact Or.inr h2
    · rw [neg_neg] at h2; exact Or.inl h2
  · rintro (h | h)
    · exact Or.inl h
    · exact Or.inr ⟨α, Or.inl rfl, PolarCongruent.refl _, h⟩

/-- The two orbits are disjoint. -/
theorem exceptional_orbits_disjoint {α : ℝ} (hα : α ≠ 0) (Z : Coeffs) :
    ¬ (PolarCongruent (wave α (special.smul α)) (wave α Z) ∧
        PolarCongruent (wave α (special.smul (-α))) (wave α Z)) := by
  rintro ⟨h1, h2⟩
  obtain ⟨L, _, hL⟩ := h1.trans h2.symm
  exact special_not_congruent hα L hL

theorem moment1 (Y : Coeffs) : mean (fun u => wave 1 Y u ^ 1) = 0 := by
  apply mean_wave_of_diagonal Y 1 (fun _ _ _ _ => 0)
  intro b0 b1 b2 l0 l1 l2 p q r s h1 h2 hp hq hr hs
  have e : mean (fun u => diagonal b0 b1 b2 l0 l1 l2 u ^ 1) =
      avg (C l0 * ((X 0 ^ 2) ^ 1 * (X 1 ^ 2) ^ 0 * (X 2 ^ 2) ^ 0) +
        C l1 * ((X 0 ^ 2) ^ 0 * (X 1 ^ 2) ^ 1 * (X 2 ^ 2) ^ 0) +
        C l2 * ((X 0 ^ 2) ^ 0 * (X 1 ^ 2) ^ 0 * (X 2 ^ 2) ^ 1)) := by
    apply mean_of_signs (by unfold diagonal; fun_prop)
    intro u
    simp only [value, map_add, map_mul, map_pow, eval_C, eval_X, diagonal_flip0, diagonal_flip1,
      diagonal_flip2, signed]
    unfold diagonal
    ring
  rw [e]
  simp only [avg_add, avg_term]
  norm_num [df]
  linarith

theorem integral_eq_of_mean {f g : Sphere → ℝ} (h : mean f = mean g) :
    ∫ u, f u ∂area = ∫ u, g u ∂area :=
  mul_left_cancel₀ (inv_ne_zero area_pos.ne') h

theorem sharp_invariants :
    (invP sharpY = 11 / 2 ∧ invQ sharpY = -21 / 8 ∧ invR sharpY = 1 / 2 ∧ invS sharpY = 1) ∧
      (invP sharpZ = 11 / 2 ∧ invQ sharpZ = 21 / 8 ∧ invR sharpZ = -1 / 2 ∧ invS sharpZ = 1) := by
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h7 : √7 ^ 2 = 7 := Real.sq_sqrt (by norm_num)
  simp only [invP, invQ, invR, invS, sharpY, sharpZ, div_pow, h3, h7]
  norm_num

/-- Moments of orders up to eight do not determine the orbit: order nine is needed. -/
theorem eight_moments_do_not_suffice :
    (∀ n ≤ 8, ∫ u, wave 1 sharpY u ^ n ∂area = ∫ u, wave 1 sharpZ u ^ n ∂area) ∧
      ∫ u, wave 1 sharpY u ^ 9 ∂area ≠ ∫ u, wave 1 sharpZ u ^ 9 ∂area := by
  obtain ⟨⟨a1, a2, a3, a4⟩, ⟨b1, b2, b3, b4⟩⟩ := sharp_invariants
  constructor
  · intro n hn
    apply integral_eq_of_mean
    interval_cases n
    · simp
    · rw [moment1, moment1]
    · rw [moment2, moment2, a1, a2, a3, a4, b1, b2, b3, b4]; norm_num [M2]
    · rw [moment3, moment3, a1, a2, a3, a4, b1, b2, b3, b4]; norm_num [M3]
    · rw [moment4, moment4, a1, a2, a3, a4, b1, b2, b3, b4]; norm_num [M4]
    · rw [moment5, moment5, a1, a2, a3, a4, b1, b2, b3, b4]; norm_num [M5]
    · rw [moment6, moment6, a1, a2, a3, a4, b1, b2, b3, b4]; norm_num [M6]
    · rw [moment7, moment7, a1, a2, a3, a4, b1, b2, b3, b4]; norm_num [M7]
    · rw [moment8, moment8, a1, a2, a3, a4, b1, b2, b3, b4]; norm_num [M8]
  · intro h
    have e : mean (fun u => wave 1 sharpY u ^ 9) = mean (fun u => wave 1 sharpZ u ^ 9) := by
      unfold mean; rw [h]
    rw [moment9, moment9, a1, a2, a3, a4, b1, b2, b3, b4] at e
    norm_num [M9] at e

end EulerSphere
