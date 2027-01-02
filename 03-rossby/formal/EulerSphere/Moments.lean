module

public import EulerSphere.Diagonalize
public import EulerSphere.MeanA
public import EulerSphere.MeanB
public import EulerSphere.MeanC
public import EulerSphere.MeanD
public import EulerSphere.Counterexample

@[expose] public section

/-!
# Moments 2, …, 9 of a degree-two state in terms of its four invariants,
and the algebra showing that they determine the invariants up to one exceptional pair.
-/

open MeasureTheory

noncomputable section
namespace EulerSphere

theorem mean_move (L : Space ≃ₗᵢ[ℝ] Space) {f : Sphere → ℝ} (hf : Continuous f) :
    mean (fun u => f (move L u)) = mean f := by
  rw [mean, mean, integral_move L hf]

/-- Reduce a moment of `wave 1 Y` to the diagonal case. -/
theorem mean_wave_of_diagonal (Y : Coeffs) (n : ℕ) (M : ℝ → ℝ → ℝ → ℝ → ℝ)
    (h : ∀ b0 b1 b2 l0 l1 l2 p q r s : ℝ, l0 + l1 + l2 = 0 → b0 ^ 2 + b1 ^ 2 + b2 ^ 2 = 1 →
      p = l0 ^ 2 + l1 ^ 2 + l2 ^ 2 → q = l0 ^ 3 + l1 ^ 3 + l2 ^ 3 →
      r = b0 ^ 2 * l0 + b1 ^ 2 * l1 + b2 ^ 2 * l2 →
      s = b0 ^ 2 * l0 ^ 2 + b1 ^ 2 * l1 ^ 2 + b2 ^ 2 * l2 ^ 2 →
      mean (fun u => diagonal b0 b1 b2 l0 l1 l2 u ^ n) = M p q r s) :
    mean (fun u => wave 1 Y u ^ n) = M (invP Y) (invQ Y) (invR Y) (invS Y) := by
  obtain ⟨L, b0, b1, b2, l0, l1, l2, hw, h1, h2, hp, hq, hr, hs⟩ := exists_diagonal Y
  rw [← mean_move L (f := fun u => wave 1 Y u ^ n) ((wave_continuous 1 Y).pow n)]
  simp only [hw]
  exact h b0 b1 b2 l0 l1 l2 _ _ _ _ h1 h2 hp hq hr hs

theorem moment2 (Y : Coeffs) : mean (fun u => wave 1 Y u ^ 2) =
    M2 (invP Y) (invQ Y) (invR Y) (invS Y) := mean_wave_of_diagonal Y 2 M2 mean_2
theorem moment3 (Y : Coeffs) : mean (fun u => wave 1 Y u ^ 3) =
    M3 (invP Y) (invQ Y) (invR Y) (invS Y) := mean_wave_of_diagonal Y 3 M3 mean_3
theorem moment4 (Y : Coeffs) : mean (fun u => wave 1 Y u ^ 4) =
    M4 (invP Y) (invQ Y) (invR Y) (invS Y) := mean_wave_of_diagonal Y 4 M4 mean_4
theorem moment5 (Y : Coeffs) : mean (fun u => wave 1 Y u ^ 5) =
    M5 (invP Y) (invQ Y) (invR Y) (invS Y) := mean_wave_of_diagonal Y 5 M5 mean_5
theorem moment6 (Y : Coeffs) : mean (fun u => wave 1 Y u ^ 6) =
    M6 (invP Y) (invQ Y) (invR Y) (invS Y) := mean_wave_of_diagonal Y 6 M6 mean_6
theorem moment7 (Y : Coeffs) : mean (fun u => wave 1 Y u ^ 7) =
    M7 (invP Y) (invQ Y) (invR Y) (invS Y) := mean_wave_of_diagonal Y 7 M7 mean_7
theorem moment8 (Y : Coeffs) : mean (fun u => wave 1 Y u ^ 8) =
    M8 (invP Y) (invQ Y) (invR Y) (invS Y) := mean_wave_of_diagonal Y 8 M8 mean_8
theorem moment9 (Y : Coeffs) : mean (fun u => wave 1 Y u ^ 9) =
    M9 (invP Y) (invQ Y) (invR Y) (invS Y) := mean_wave_of_diagonal Y 9 M9 mean_9

set_option maxHeartbeats 1000000 in
/-- Equality of the moments 2, …, 9 forces equality of the invariants, except for
`p = 11/2`, `s = 1`, `r = ±1`, `r' = -r`. -/
theorem invariants_of_moments {p q r s p' q' r' s' : ℝ}
    (h2 : M2 p q r s = M2 p' q' r' s') (h3 : M3 p q r s = M3 p' q' r' s')
    (h4 : M4 p q r s = M4 p' q' r' s') (h5 : M5 p q r s = M5 p' q' r' s')
    (h6 : M6 p q r s = M6 p' q' r' s') (h7 : M7 p q r s = M7 p' q' r' s')
    (h8 : M8 p q r s = M8 p' q' r' s') (h9 : M9 p q r s = M9 p' q' r' s') :
    (p = p' ∧ q = q' ∧ r = r' ∧ s = s') ∨
      (p = 11 / 2 ∧ s = 1 ∧ p' = 11 / 2 ∧ s' = 1 ∧ r ^ 2 = 1 ∧ r' = -r) := by
  unfold M2 at h2; unfold M3 at h3; unfold M4 at h4; unfold M5 at h5
  unfold M6 at h6; unfold M7 at h7; unfold M8 at h8; unfold M9 at h9
  obtain rfl : p = p' := by linarith
  obtain rfl : s = s' := by linarith
  obtain ⟨d, rfl⟩ : ∃ d, r' = r + d := ⟨r' - r, by ring⟩
  obtain rfl : q' = q - 21 / 4 * d := by linarith
  by_cases hd : d = 0
  · left; subst hd; simp
  right
  obtain rfl : p = 11 / 2 := by
    have h : d * (p - 11 / 2) = 0 := by linear_combination (-231 / 32) * h5
    rcases mul_eq_zero.mp h with h | h
    · exact absurd h hd
    · linarith
  obtain rfl : s = 1 := by
    have h : d * (s - 1) = 0 := by linear_combination (429 / 256) * h7
    rcases mul_eq_zero.mp h with h | h
    · exact absurd h hd
    · linarith
  -- `K = q + 21/4 r`, `T = r + r'`
  have e6 : (128 / 1001) * (q + 21 / 4 * r) - (2048 / 3003) * (2 * r + d) = 0 := by
    have h : d * ((128 / 1001) * (q + 21 / 4 * r) - (2048 / 3003) * (2 * r + d)) = 0 := by
      linear_combination (-1) * h6
    exact (mul_eq_zero.mp h).resolve_left hd
  have e8 : (19456 / 21879) * (q + 21 / 4 * r) - (40960 / 7293) * (2 * r + d) = 0 := by
    have h : d * ((19456 / 21879) * (q + 21 / 4 * r) - (40960 / 7293) * (2 * r + d)) = 0 := by
      linear_combination (-1) * h8
    exact (mul_eq_zero.mp h).resolve_left hd
  have hT : d = -2 * r := by linarith
  have hK : q = -21 / 4 * r := by linarith
  clear h3 h5 h6 h7 h8 h4 h2 e6 e8
  have hr : r ≠ 0 := fun h0 => hd (by rw [hT, h0]; ring)
  subst hT hK
  have h1 : r * (r ^ 2 - 1) = 0 := by linear_combination (46189 / 65536) * h9
  have h2 : r ^ 2 - 1 = 0 := (mul_eq_zero.mp h1).resolve_left hr
  exact ⟨rfl, rfl, rfl, rfl, by linarith, by ring⟩

end EulerSphere
