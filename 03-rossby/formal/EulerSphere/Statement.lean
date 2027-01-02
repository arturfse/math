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

end EulerSphere
