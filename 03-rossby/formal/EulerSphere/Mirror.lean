module

public import EulerSphere.Steady

@[expose] public section

/-!
The equatorial reflection acts on absolute vorticity with an extra sign.
For a fixed nonzero linear term it accounts for the entire ambiguity
beyond polar composition. The sign preserves the law precisely for
distributions symmetric about zero.
-/
open MeasureTheory MvPolynomial
noncomputable section
namespace EulerSphere

theorem flip_twice (x : Sphere) : move (flip 2) (move (flip 2) x) = x := by
  apply Subtype.ext
  ext i
  by_cases h : i = 2 <;> simp [flip_coord, h]

theorem signed_involution (f : Sphere → ℝ) : equatorial (equatorial f) = f := by
  funext x
  simp [equatorial, flip_twice]

theorem signed_wave (α : ℝ) (Y : Coeffs) :
    equatorial (wave α Y) = wave α ⟨-Y.a, Y.b, Y.c, -Y.d, -Y.e⟩ := by
  funext x
  simp [equatorial, wave, harmonic, flip_coord]
  ring

theorem signed_special (α t : ℝ) :
    equatorial (wave α (special.smul t)) = wave α (special.smul (-t)) := by
  rw [signed_wave]
  simp [Coeffs.smul, special]

theorem signed_law (f : Sphere → ℝ) (hf : Continuous f) :
    Rearrangement f (equatorial f) ↔ Rearrangement f (fun x => -f x) := by
  have hh : Rearrangement (fun x => -f x) (equatorial f) := by
    apply rearrangement_of_moments hf.neg (hf.neg.comp (move_continuous (flip 2)))
    intro n
    exact (integral_move (flip 2) (f := fun x => (-f x) ^ n) (hf.neg.pow n)).symm
  exact ⟨fun h => h.trans hh.symm, fun h => h.trans hh⟩

theorem PolarCongruent.equatorial_map {f g : Sphere → ℝ} (h : PolarCongruent f g) :
    PolarCongruent (equatorial f) (equatorial g) := by
  obtain ⟨L, hn, hL⟩ := h
  have hr : flip 2 north = -north := by
    ext i
    fin_cases i <;> simp [flip_apply, north]
  refine ⟨((flip 2).trans L).trans (flip 2), ?_, fun x => ?_⟩
  · change flip 2 (L (flip 2 north)) = north
    rw [hr, map_neg, hn, map_neg, hr, neg_neg]
  · change -g (move (flip 2) x) =
      -f (move (flip 2) (move (flip 2) (move L (move (flip 2) x))))
    rw [hL, flip_twice]

theorem signed_classification {α : ℝ} (hα : α ≠ 0) (Y Z : Coeffs) :
    Rearrangement (wave α Y) (wave α Z) ↔
      PolarCongruent (wave α Y) (wave α Z) ∨
      (Rearrangement (wave α Y) (fun x => -wave α Y x) ∧
       PolarCongruent (equatorial (wave α Y)) (wave α Z)) := by
  have hf := wave_continuous α Y
  have hs : Continuous (equatorial (wave α Y)) := hf.neg.comp (move_continuous (flip 2))
  constructor
  · intro h
    rcases (classification hα Y Z).mp h with h0 | ⟨t, _, h1, h2⟩
    · exact Or.inl h0
    · have h3 := h1.equatorial_map
      rw [signed_special] at h3
      have h4 := h3.symm.trans h2
      exact Or.inr ⟨(signed_law _ hf).mp (h.trans (h4.rearrangement hs).symm), h4⟩
  · rintro (h | ⟨h, hg⟩)
    · exact h.rearrangement hf
    · exact ((signed_law _ hf).mpr h).trans (hg.rearrangement hs)

theorem mirror_obstruction :
    ¬ Rearrangement (wave 1 ⟨1,0,0,0,0⟩) (equatorial (wave 1 ⟨1,0,0,0,0⟩)) := by
  rw [signed_wave]
  intro h
  have h3 := mean_eq (α := 1) (by norm_num)
    (moments_of_rearrangement (wave_continuous _ _) (wave_continuous _ _) h 3)
  rw [moment3, moment3] at h3
  norm_num [M3, invQ, invR, Coeffs.smul] at h3

namespace Steady

theorem mirror_scalars (ω s : ℝ) :
    equatorial (value (stream ω s)) = value (stream ω (-s)) ∧
    equatorial (value (vort ω (stream ω s))) = value (vort ω (stream ω (-s))) := by
  constructor
  · funext x
    simp [equatorial, stream_value, harmonic, special, flip_coord]
    ring
  · rw [vort_value, vort_value, signed_special, neg_mul]

theorem mirror_velocity (ω s : ℝ) (x : Sphere) (i : Fin 3) :
    value (velocity (stream ω (-s)) i) x =
      (if i = 2 then (-1 : ℝ) else 1) *
        value (velocity (stream ω s) i) (move (flip 2) x) := by
  fin_cases i <;>
    simp [velocity, stream, value, Derivation.leibniz, Derivation.leibniz_pow,
      gen01_0, gen01_1, gen01_2, gen02_0, gen02_1, gen02_2, gen12_0, gen12_1, gen12_2,
      smul_eq_mul, nsmul_eq_mul, flip_coord] <;> ring_nf <;> simp

end Steady
end EulerSphere
