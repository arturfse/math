module

public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Algebra.MvPolynomial.Derivation
public import Mathlib.MeasureTheory.Integral.Bochner.Set

@[expose] public section

/-!
# The objects in the Cao–Wang–Zuo conjecture (arXiv:2305.03279v4, Remark 6.3)

Only Mathlib is used here. `x 0, x 1, x 2` are the Cartesian coordinates `x₁, x₂, x₃`
of a point of the unit sphere, so `x 2 = sin θ` (θ = latitude).
-/

open MeasureTheory

noncomputable section
namespace EulerSphere

abbrev Space := EuclideanSpace ℝ (Fin 3)
abbrev Sphere := Metric.sphere (0 : Space) 1

/-- Surface area on the unit sphere (Mathlib's measure induced by Lebesgue measure). -/
def area : Measure Sphere := (volume : Measure Space).toSphere

/-- Coefficients of a degree-two spherical harmonic in formula (6.1) of the paper. -/
structure Coeffs where
  (a b c d e : ℝ)

/-- `Y = a(3 sin²θ - 1) + b sin 2θ cos φ + c sin 2θ sin φ + d cos²θ cos 2φ + e cos²θ sin 2φ`. -/
def harmonic (Y : Coeffs) (x : Sphere) : ℝ :=
  Y.a * (3 * x.val 2 ^ 2 - 1) + 2 * Y.b * (x.val 2 * x.val 0) + 2 * Y.c * (x.val 2 * x.val 1)
    + Y.d * (x.val 0 ^ 2 - x.val 1 ^ 2) + 2 * Y.e * (x.val 0 * x.val 1)

/-- The degree-two Rossby–Haurwitz state `α sin θ + Y` (absolute vorticity). -/
def wave (α : ℝ) (Y : Coeffs) (x : Sphere) : ℝ := α * x.val 2 + harmonic Y x

/-- `g` is a rearrangement of `f`: superlevel sets have equal area. -/
def Rearrangement (f g : Sphere → ℝ) : Prop :=
  ∀ s : ℝ, area {x | s < f x} = area {x | s < g x}

/-- Action of a linear isometry on the sphere. -/
def move (L : Space ≃ₗᵢ[ℝ] Space) (x : Sphere) : Sphere :=
  ⟨L x.val, by
    have hx := x.property
    rw [Metric.mem_sphere, dist_zero_right] at hx ⊢
    rw [L.norm_map, hx]⟩

/-- The north pole. -/
def north : Space := EuclideanSpace.single 2 1

/-- `g ∈ 𝓗_f`: `g = f ∘ L` for an orthogonal map `L` fixing the polar axis pointwise. -/
def PolarCongruent (f g : Sphere → ℝ) : Prop :=
  ∃ L : Space ≃ₗᵢ[ℝ] Space, L north = north ∧ ∀ x, g x = f (move L x)

/-- The conjecture of Remark 6.3: for `α ≠ 0` and `Y ≠ 0` in `𝔼₂`,
`𝓗_{α sin θ + Y} = 𝓡_{α sin θ + Y} ∩ (α sin θ + 𝔼₂)`. -/
def Conjecture : Prop :=
  ∀ (α : ℝ) (Y : Coeffs), α ≠ 0 → harmonic Y ≠ 0 →
    ∀ Z : Coeffs, Rearrangement (wave α Y) (wave α Z) ↔ PolarCongruent (wave α Y) (wave α Z)

/-- The exceptional harmonic `W = (3 sin²θ - 1)/2 + √2 cos²θ cos 2φ`. -/
def special : Coeffs := ⟨1 / 2, 0, 0, √2, 0⟩

/-- Scaling of coefficients. -/
def Coeffs.smul (t : ℝ) (Y : Coeffs) : Coeffs := ⟨t * Y.a, t * Y.b, t * Y.c, t * Y.d, t * Y.e⟩

open MvPolynomial
abbrev R := MvPolynomial (Fin 3) ℝ
/-- Evaluate a polynomial on the unit sphere. -/
def value (p : R) (u : Sphere) : ℝ := eval (fun i => u.val i) p
/-- The infinitesimal rotation xⱼ∂ᵢ − xᵢ∂ⱼ. -/
def gen (i j : Fin 3) : Derivation ℝ R R :=
  (X j : R) • pderiv i - (X i : R) • pderiv j
/-- The tangential gradient pairing, expressed through infinitesimal rotations. -/
def Gam (p q : R) : R :=
  gen 0 1 p * gen 0 1 q + gen 0 2 p * gen 0 2 q + gen 1 2 p * gen 1 2 q
/-- Central inversion in three dimensions. -/
def antipode : Space ≃ₗᵢ[ℝ] Space := LinearIsometryEquiv.neg ℝ
/-- First harmonic for the eight-moment example with α = 1. -/
def sharpY : Coeffs := ⟨1 / 4, √3 / 2, 0, -1 / 4, √7 / 2⟩
/-- Second harmonic for the eight-moment example with α = 1. -/
def sharpZ : Coeffs := ⟨-1 / 4, √3 / 2, 0, 1 / 4, √7 / 2⟩

namespace Steady

/-- Polynomial representatives for the streamfunctions when s = ±1. -/
def stream (ω s : ℝ) : R :=
  -(C ω * C (1 / 2)) * (X 2 + C s * (X 2 ^ 2 - C (1 / 2) * (X 0 ^ 2 + X 1 ^ 2) +
    C √2 * (X 0 ^ 2 - X 1 ^ 2)))

/-- Absolute vorticity, the spherical Laplacian plus the planetary term. -/
def vort (ω : ℝ) (P : R) : R :=
  gen 0 1 (gen 0 1 P) + gen 0 2 (gen 0 2 P) + gen 1 2 (gen 1 2 P) + C (2 * ω) * X 2

/-- The three polynomial components of x × ∇P. -/
def velocity (P : R) : Fin 3 → R := ![-gen 1 2 P, gen 0 2 P, -gen 0 1 P]

/-- Advection of Z by the velocity derived from P. -/
def transport (P Z : R) : R :=
  velocity P 0 * pderiv 0 Z + velocity P 1 * pderiv 1 Z + velocity P 2 * pderiv 2 Z

/-- Kinetic energy for the area measure on the sphere. -/
def energy (P : R) : ℝ := (∫ x, value (Gam P P) x ∂area) / 2

/-- A degree-one moment in the i-th coordinate. -/
def mode (Z : R) (i : Fin 3) : ℝ := ∫ x, x.val i * value Z x ∂area

end Steady

/-- Reflections in the coordinate planes. The third coordinate is indexed by 2. -/
def flip (i : Fin 3) : Space ≃ₗᵢ[ℝ] Space :=
  LinearIsometryEquiv.piLpCongrRight 2
    (fun j => if j = i then LinearIsometryEquiv.neg ℝ else LinearIsometryEquiv.refl ℝ ℝ)

/-- Absolute vorticity transforms by signed equatorial reflection. -/
def equatorial (f : Sphere → ℝ) (x : Sphere) : ℝ := -f (move (flip 2) x)

theorem conjecture_false : ¬ Conjecture := by sorry

theorem special_rearrangement (α : ℝ) :
    Rearrangement (wave α (special.smul α)) (wave α (special.smul (-α))) := by sorry

theorem special_not_congruent {α : ℝ} (hα : α ≠ 0) (L : Space ≃ₗᵢ[ℝ] Space) :
    ¬ ∀ x, wave α (special.smul (-α)) x = wave α (special.smul α) (move L x) := by sorry

theorem special_rearrangement_pure :
    Rearrangement (wave 1 special) (wave 0 ⟨0, 0, 0, 2, 0⟩) := by sorry

theorem classification {α : ℝ} (hα : α ≠ 0) (Y Z : Coeffs) :
    Rearrangement (wave α Y) (wave α Z) ↔
      PolarCongruent (wave α Y) (wave α Z) ∨ ∃ t, (t = α ∨ t = -α) ∧
        PolarCongruent (wave α (special.smul t)) (wave α Y) ∧
        PolarCongruent (wave α (special.smul (-t))) (wave α Z) := by sorry

theorem conjecture_holds_otherwise {α : ℝ} (hα : α ≠ 0) (Y : Coeffs)
    (h1 : ¬ PolarCongruent (wave α (special.smul α)) (wave α Y))
    (h2 : ¬ PolarCongruent (wave α (special.smul (-α))) (wave α Y)) (Z : Coeffs) :
    Rearrangement (wave α Y) (wave α Z) ↔ PolarCongruent (wave α Y) (wave α Z) := by sorry

theorem nine_moments_suffice {α : ℝ} (hα : α ≠ 0) (Y Z : Coeffs)
    (h : ∀ n ∈ Finset.Icc 2 9, ∫ u, wave α Y u ^ n ∂area = ∫ u, wave α Z u ^ n ∂area) :
    PolarCongruent (wave α Y) (wave α Z) ∨ ∃ t, (t = α ∨ t = -α) ∧
      PolarCongruent (wave α (special.smul t)) (wave α Y) ∧
      PolarCongruent (wave α (special.smul (-t))) (wave α Z) := by sorry

theorem exceptional_fibre {α : ℝ} (hα : α ≠ 0) (Z : Coeffs) :
    Rearrangement (wave α (special.smul α)) (wave α Z) ↔
      PolarCongruent (wave α (special.smul α)) (wave α Z) ∨
        PolarCongruent (wave α (special.smul (-α))) (wave α Z) := by sorry

theorem exceptional_orbits_disjoint {α : ℝ} (hα : α ≠ 0) (Z : Coeffs) :
    ¬ (PolarCongruent (wave α (special.smul α)) (wave α Z) ∧
        PolarCongruent (wave α (special.smul (-α))) (wave α Z)) := by sorry

theorem eight_moments_do_not_suffice :
    (∀ n ≤ 8, ∫ u, wave 1 sharpY u ^ n ∂area = ∫ u, wave 1 sharpZ u ^ n ∂area) ∧
      ∫ u, wave 1 sharpY u ^ 9 ∂area ≠ ∫ u, wave 1 sharpZ u ^ 9 ∂area := by sorry

namespace Steady

theorem scalar_identity (ω s : ℝ) : vort ω (stream ω s) = -6 * stream ω s := by sorry

theorem stationary (ω s : ℝ) : transport (stream ω s) (vort ω (stream ω s)) = 0 := by sorry

theorem stream_value (ω s : ℝ) (x : Sphere) :
    value (stream ω s) x = -ω / 2 * (x.val 2 + s * harmonic special x) := by sorry

theorem vort_value (ω s : ℝ) :
    value (vort ω (stream ω s)) = wave (3 * ω) (special.smul (s * (3 * ω))) := by sorry

theorem antipodal_velocity (ω : ℝ) (x : Sphere) (i : Fin 3) :
    value (velocity (stream ω (-1)) i) x =
      -value (velocity (stream ω 1) i) (move antipode x) := by sorry

theorem energy_eq (ω : ℝ) : energy (stream ω 1) = energy (stream ω (-1)) := by sorry

theorem modes_eq (ω : ℝ) (i : Fin 3) :
    mode (vort ω (stream ω 1)) i = mode (vort ω (stream ω (-1))) i := by sorry

theorem identical_laws (ω : ℝ) : area.map (value (vort ω (stream ω 1))) =
    area.map (value (vort ω (stream ω (-1)))) := by sorry

theorem casimirs (ω : ℝ) (Φ : ℝ → ℝ) (hΦ : Measurable Φ) :
    (∫ x, Φ (value (vort ω (stream ω 1)) x) ∂area) =
    ∫ x, Φ (value (vort ω (stream ω (-1))) x) ∂area := by sorry

theorem scalar_separation {ω : ℝ} (hω : ω ≠ 0) (L : Space ≃ₗᵢ[ℝ] Space) :
    (¬ ∀ x, value (vort ω (stream ω (-1))) x = value (vort ω (stream ω 1)) (move L x)) ∧
    (¬ ∀ x, value (stream ω (-1)) x = value (stream ω 1) (move L x)) := by sorry

end Steady

theorem signed_involution (f : Sphere → ℝ) : equatorial (equatorial f) = f := by sorry

theorem signed_wave (α : ℝ) (Y : Coeffs) :
    equatorial (wave α Y) = wave α ⟨-Y.a, Y.b, Y.c, -Y.d, -Y.e⟩ := by sorry

theorem signed_special (α t : ℝ) :
    equatorial (wave α (special.smul t)) = wave α (special.smul (-t)) := by sorry

theorem signed_law (f : Sphere → ℝ) (hf : Continuous f) :
    Rearrangement f (equatorial f) ↔ Rearrangement f (fun x => -f x) := by sorry

theorem signed_classification {α : ℝ} (hα : α ≠ 0) (Y Z : Coeffs) :
    Rearrangement (wave α Y) (wave α Z) ↔
      PolarCongruent (wave α Y) (wave α Z) ∨
      (Rearrangement (wave α Y) (fun x => -wave α Y x) ∧
       PolarCongruent (equatorial (wave α Y)) (wave α Z)) := by sorry

theorem mirror_obstruction :
    ¬ Rearrangement (wave 1 ⟨1,0,0,0,0⟩) (equatorial (wave 1 ⟨1,0,0,0,0⟩)) := by sorry

namespace Steady

theorem mirror_scalars (ω s : ℝ) :
    equatorial (value (stream ω s)) = value (stream ω (-s)) ∧
    equatorial (value (vort ω (stream ω s))) = value (vort ω (stream ω (-s))) := by sorry

theorem mirror_velocity (ω s : ℝ) (x : Sphere) (i : Fin 3) :
    value (velocity (stream ω (-s)) i) x =
      (if i = 2 then (-1 : ℝ) else 1) *
        value (velocity (stream ω s) i) (move (flip 2) x) := by sorry

end Steady
end EulerSphere
