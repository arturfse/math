module

public import EulerSphere.Moments
public import EulerSphere.Orbits

@[expose] public section

/-!
# Complete description of `𝓡_{α sin θ + Y} ∩ (α sin θ + 𝔼₂)` for `α ≠ 0`

The conjectured equality with `𝓗_{α sin θ + Y}` holds for every state except those
congruent to `α(sin θ ± W)`; there the intersection consists of exactly two orbits.
Moments of orders 2, …, 9 already decide, and order 9 cannot be dropped.
-/

open MeasureTheory

noncomputable section
namespace EulerSphere

theorem wave_scale {α : ℝ} (hα : α ≠ 0) (Y : Coeffs) (u : Sphere) :
    wave α Y u = α * wave 1 (Y.smul α⁻¹) u := by
  simp only [wave, harmonic, Coeffs.smul]
  field_simp

theorem moment_scale {α : ℝ} (hα : α ≠ 0) (Y : Coeffs) (n : ℕ) :
    ∫ u, wave α Y u ^ n ∂area =
      α ^ n * area.real Set.univ * mean (fun u => wave 1 (Y.smul α⁻¹) u ^ n) := by
  simp only [wave_scale hα Y, mul_pow, integral_const_mul, mean]
  have := area_pos.ne'
  field_simp

theorem mean_eq {α : ℝ} (hα : α ≠ 0) {Y Z : Coeffs} {n : ℕ}
    (h : ∫ u, wave α Y u ^ n ∂area = ∫ u, wave α Z u ^ n ∂area) :
    mean (fun u => wave 1 (Y.smul α⁻¹) u ^ n) = mean (fun u => wave 1 (Z.smul α⁻¹) u ^ n) := by
  rw [moment_scale hα, moment_scale hα] at h
  exact mul_left_cancel₀ (mul_ne_zero (pow_ne_zero n hα) area_pos.ne') h

theorem PolarCongruent.scale {α : ℝ} (hα : α ≠ 0) {Y Z : Coeffs}
    (h : PolarCongruent (wave 1 (Y.smul α⁻¹)) (wave 1 (Z.smul α⁻¹))) :
    PolarCongruent (wave α Y) (wave α Z) := by
  obtain ⟨L, hn, hL⟩ := h
  exact ⟨L, hn, fun x => by rw [wave_scale hα Z, wave_scale hα Y, hL x]⟩

theorem smul_smul_special {α r : ℝ} (hα : α ≠ 0) :
    (special.smul (α * r)).smul α⁻¹ = special.smul r := by
  simp only [Coeffs.smul, special]
  congr 1 <;> field_simp

theorem special_case {α r : ℝ} (hα : α ≠ 0) {Y : Coeffs} (hr : r ^ 2 = 1)
    (h1 : invP (Y.smul α⁻¹) = 11 / 2) (h2 : invS (Y.smul α⁻¹) = 1)
    (h3 : invR (Y.smul α⁻¹) = r) :
    PolarCongruent (wave α (special.smul (α * r))) (wave α Y) := by
  apply PolarCongruent.scale hα
  rw [smul_smul_special hα]
  have hs : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  generalize Y.smul α⁻¹ = Z at *
  obtain ⟨a, b, c, d, e⟩ := Z
  simp only [invP, invS, invR] at h1 h2 h3
  have ha : a ^ 2 = 1 / 4 := by rw [← hr, ← h3]; ring
  have hg : b ^ 2 + c ^ 2 = 0 := by linarith
  have hb : b = 0 := by nlinarith [sq_nonneg b, sq_nonneg c]
  have hc : c = 0 := by nlinarith [sq_nonneg b, sq_nonneg c]
  subst hb hc
  apply congruent_of_invariants
  · simp only [Coeffs.smul, special]; linarith
  · simp [invG, Coeffs.smul, special]
  · simp only [invH, Coeffs.smul, special]
    linear_combination r ^ 2 * hs + 2 * hr - h1 / 2 + 3 * ha
  · simp [invK, Coeffs.smul, special]

/-- Equality of the moments of orders `2, …, 9` already forces the alternative. -/
theorem nine_moments_suffice {α : ℝ} (hα : α ≠ 0) (Y Z : Coeffs)
    (h : ∀ n ∈ Finset.Icc 2 9, ∫ u, wave α Y u ^ n ∂area = ∫ u, wave α Z u ^ n ∂area) :
    PolarCongruent (wave α Y) (wave α Z) ∨ ∃ t, (t = α ∨ t = -α) ∧
      PolarCongruent (wave α (special.smul t)) (wave α Y) ∧
      PolarCongruent (wave α (special.smul (-t))) (wave α Z) := by
  have m (n : ℕ) (hn : n ∈ Finset.Icc 2 9) := mean_eq hα (h n hn)
  have m2 := m 2 (by decide); rw [moment2, moment2] at m2
  have m3 := m 3 (by decide); rw [moment3, moment3] at m3
  have m4 := m 4 (by decide); rw [moment4, moment4] at m4
  have m5 := m 5 (by decide); rw [moment5, moment5] at m5
  have m6 := m 6 (by decide); rw [moment6, moment6] at m6
  have m7 := m 7 (by decide); rw [moment7, moment7] at m7
  have m8 := m 8 (by decide); rw [moment8, moment8] at m8
  have m9 := m 9 (by decide); rw [moment9, moment9] at m9
  rcases invariants_of_moments m2 m3 m4 m5 m6 m7 m8 m9 with
    ⟨hp, hq, hr, hs⟩ | ⟨hp, hs, hp', hs', hr, hr'⟩
  · left
    apply PolarCongruent.scale hα
    generalize Y.smul α⁻¹ = A at *
    generalize Z.smul α⁻¹ = B at *
    clear m m2 m3 m4 m5 m6 m7 m8 m9
    have ha : A.a = B.a := by simp only [invR] at hr; linarith
    have hg : invG A = invG B := by
      simp only [invS, ha] at hs; simp only [invG]; linarith
    have hh : invH A = invH B := by
      simp only [invP, ha] at hp; simp only [invG] at hg; simp only [invH]; linarith
    have hk : invK A = invK B := by
      simp only [invQ, ha] at hq
      simp only [invG] at hg; simp only [invH] at hh; simp only [invK]
      linear_combination (1 / 3) * hq - B.a * hg + 2 * B.a * hh
    exact congruent_of_invariants 1 ha hg hh hk
  · right
    have hr2 : invR (Y.smul α⁻¹) = 1 ∨ invR (Y.smul α⁻¹) = -1 := mul_self_eq_one_iff.mp (by rw [← sq]; exact hr)
    refine ⟨α * invR (Y.smul α⁻¹), ?_, special_case hα hr hp hs rfl, ?_⟩
    · rcases hr2 with h1 | h1 <;> rw [h1] <;> simp
    · have h1 := special_case (r := -invR (Y.smul α⁻¹)) hα (by rw [neg_sq]; exact hr) hp' hs' hr'
      rwa [mul_neg] at h1

theorem Rearrangement.trans {f g h : Sphere → ℝ} (h1 : Rearrangement f g)
    (h2 : Rearrangement g h) : Rearrangement f h := fun s => (h1 s).trans (h2 s)

theorem Rearrangement.symm {f g : Sphere → ℝ} (h : Rearrangement f g) : Rearrangement g f :=
  fun s => (h s).symm

/-- Two degree-two states with the same `α ≠ 0` are rearrangements of each other if and only if
they are congruent by a symmetry of the polar axis, or they form the exceptional pair. -/
theorem classification {α : ℝ} (hα : α ≠ 0) (Y Z : Coeffs) :
    Rearrangement (wave α Y) (wave α Z) ↔
      PolarCongruent (wave α Y) (wave α Z) ∨ ∃ t, (t = α ∨ t = -α) ∧
        PolarCongruent (wave α (special.smul t)) (wave α Y) ∧
        PolarCongruent (wave α (special.smul (-t))) (wave α Z) := by
  constructor
  · intro h
    exact nine_moments_suffice hα Y Z fun n _ =>
      moments_of_rearrangement (wave_continuous _ _) (wave_continuous _ _) h n
  · rintro (h | ⟨t, ht, h1, h2⟩)
    · exact h.rearrangement (wave_continuous _ _)
    · have h0 : Rearrangement (wave α (special.smul t)) (wave α (special.smul (-t))) := by
        rcases ht with rfl | rfl
        · exact special_rearrangement t
        · rw [neg_neg]; exact (special_rearrangement α).symm
      exact (h1.rearrangement (wave_continuous _ _)).symm.trans
        (h0.trans (h2.rearrangement (wave_continuous _ _)))

/-- The conjectured equality holds for every non-exceptional state. -/
theorem conjecture_holds_otherwise {α : ℝ} (hα : α ≠ 0) (Y : Coeffs)
    (h1 : ¬ PolarCongruent (wave α (special.smul α)) (wave α Y))
    (h2 : ¬ PolarCongruent (wave α (special.smul (-α))) (wave α Y)) (Z : Coeffs) :
    Rearrangement (wave α Y) (wave α Z) ↔ PolarCongruent (wave α Y) (wave α Z) := by
  rw [classification hα]
  refine ⟨?_, Or.inl⟩
  rintro (h | ⟨t, rfl | rfl, h, _⟩)
  · exact h
  · exact absurd h h1
  · exact absurd h h2

end EulerSphere
