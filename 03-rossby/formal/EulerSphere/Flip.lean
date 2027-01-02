module

public import EulerSphere.MomentDefs

@[expose] public section

/-!
# Averaging over sign changes of the coordinates
-/

open MeasureTheory MvPolynomial

noncomputable section
namespace EulerSphere

/-- Normalized integral of a function. -/
def mean (f : Sphere → ℝ) : ℝ := (area.real Set.univ)⁻¹ * ∫ u, f u ∂area

theorem mean_value (p : R) : mean (value p) = avg p := rfl

theorem flip_apply (i j : Fin 3) (u : Space) : flip i u j = if j = i then -u j else u j := by
  by_cases h : j = i <;> simp [flip, h]

theorem flip_coord (i j : Fin 3) (u : Sphere) :
    (move (flip i) u).val j = if j = i then -u.val j else u.val j := flip_apply i j u.val

/-- A diagonal quadratic polynomial with a linear part. -/
def diagonal (b0 b1 b2 l0 l1 l2 : ℝ) (u : Sphere) : ℝ :=
  b0 * u.val 0 + b1 * u.val 1 + b2 * u.val 2
    + (l0 * u.val 0 ^ 2 + l1 * u.val 1 ^ 2 + l2 * u.val 2 ^ 2)

@[fun_prop]
theorem coord_cont (i : Fin 3) : Continuous fun u : Sphere => u.val i := coord_continuous i

theorem diagonal_flip0 (b0 b1 b2 l0 l1 l2 : ℝ) (u : Sphere) :
    diagonal b0 b1 b2 l0 l1 l2 (move (flip 0) u) = diagonal (-b0) b1 b2 l0 l1 l2 u := by
  unfold diagonal; rw [flip_coord, flip_coord, flip_coord]; simp

theorem diagonal_flip1 (b0 b1 b2 l0 l1 l2 : ℝ) (u : Sphere) :
    diagonal b0 b1 b2 l0 l1 l2 (move (flip 1) u) = diagonal b0 (-b1) b2 l0 l1 l2 u := by
  unfold diagonal; rw [flip_coord, flip_coord, flip_coord]; simp

theorem diagonal_flip2 (b0 b1 b2 l0 l1 l2 : ℝ) (u : Sphere) :
    diagonal b0 b1 b2 l0 l1 l2 (move (flip 2) u) = diagonal b0 b1 (-b2) l0 l1 l2 u := by
  unfold diagonal; rw [flip_coord, flip_coord, flip_coord]; simp

/-- Sum over the eight sign changes. -/
def signed (f : Sphere → ℝ) (u : Sphere) : ℝ :=
  let g := fun v => f v + f (move (flip 0) v)
  let h := fun v => g v + g (move (flip 1) v)
  h u + h (move (flip 2) u)

theorem move_continuous (L : Space ≃ₗᵢ[ℝ] Space) : Continuous (move L) :=
  (L.continuous.comp continuous_subtypeVal).subtype_mk _

theorem integral_two (i : Fin 3) {f : Sphere → ℝ} (hf : Continuous f) :
    ∫ u, (f u + f (move (flip i) u)) ∂area = 2 * ∫ u, f u ∂area := by
  have h := integral_add (μ := area) (f := f) (g := fun u => f (move (flip i) u))
    (integrable_of_continuous hf) (integrable_of_continuous (hf.comp (move_continuous _)))
  rw [h, integral_move _ hf]
  ring

theorem integral_signed {f : Sphere → ℝ} (hf : Continuous f) :
    ∫ u, signed f u ∂area = 8 * ∫ u, f u ∂area := by
  have h1 : Continuous fun v => f v + f (move (flip 0) v) := hf.add (hf.comp (move_continuous _))
  have h2 : Continuous fun v => (f v + f (move (flip 0) v)) +
      (f (move (flip 1) v) + f (move (flip 0) (move (flip 1) v))) :=
    h1.add (h1.comp (move_continuous _))
  change ∫ u, ((fun v => (f v + f (move (flip 0) v)) +
      (f (move (flip 1) v) + f (move (flip 0) (move (flip 1) v)))) u + _) ∂area = _
  rw [integral_two 2 h2, integral_two 1 h1, integral_two 0 hf]
  ring

theorem mean_of_signs {f : Sphere → ℝ} (hf : Continuous f) {P : R}
    (h : ∀ u, signed f u = 8 * value P u) : mean f = avg P := by
  have e := integral_signed hf
  simp only [h] at e
  rw [integral_const_mul] at e
  rw [mean, avg_def, I_def]
  congr 1
  linarith

end EulerSphere
