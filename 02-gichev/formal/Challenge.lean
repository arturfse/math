module

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Harmonic.Analytic
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.LinearAlgebra.LinearIndependent.Basic
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.RingTheory.MvPolynomial.EulerIdentity
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.Topology.Algebra.MvPolynomial

/-!
# Counting common zeros of spherical harmonics

The main statement is `gichev_complete`. It counts unit vectors, so opposite points
are distinct. A branch at a zero is counted once for its unoriented tangent line.
For an infinite intersection we make no assertion about finite sums.

The auxiliary claims describe sharpness, local winding numbers and the
possible indices of harmonic germs. The last theorem gives a pair of quintics
whose common real zeros on the sphere escape every finite cover by planes.

All imports are from Mathlib. The holes in this specification are intentional.
The proofs are built separately through `Solution`.
-/

@[expose] public section

section
open Finset MeasureTheory MvPolynomial unitInterval Real
noncomputable section
namespace ForgetDB.Harmonics.Signed

/-- A real polynomial in three variables. Homogeneity and harmonicity are imposed separately. -/
abbrev Form := MvPolynomial (Fin 3) ℝ

/-- Coordinates in the affine chart with third coordinate equal to one. -/
abbrev Point := ℝ × ℝ

/-- Lift a pair of real coordinates to the plane z = 1. -/
def affine (p : Point) : Fin 3 → ℝ := ![p.1, p.2, 1]

/-- Restrict the polynomial to the affine chart by evaluation. -/
def onChart (f : Form) (p : Point) : ℝ := eval (affine p) f

end ForgetDB.Harmonics.Signed
end
end

section
noncomputable section
namespace ForgetDB.Harmonics.Signed.Gichev
open unitInterval Real Filter Topology

/-- The trace avoids zero and admits a continuous argument whose total change is 2π times d. The traces used for indices are closed. -/
def Winds (f : I → ℂ) (d : ℤ) : Prop :=
  (∀ t, f t ≠ 0) ∧ ∃ a : I → ℝ, Continuous a ∧ a 1 - a 0 = d * (2*π) ∧
     ∀ t, (a t : Real.Angle) = ((f t).arg : Real.Angle)
end ForgetDB.Harmonics.Signed.Gichev
end
end

section
noncomputable section
namespace ForgetDB.Harmonics.Signed.Gichev
open unitInterval Real Filter Topology

/-- A real function of a scale parameter and an angle in radians. -/
abbrev Signal := ℝ → ℝ → ℝ

/-- A jointly C¹ family with matching endpoints for small positive scales and a nonzero pure cosine of frequency k at scale zero. -/
def Tone (F : Signal) (k : ℕ) : Prop :=
  ContDiff ℝ 1 (Function.uncurry F) ∧
  (∀ᶠ s in 𝓝[>] (0:ℝ), F s (((2 : ℕ) : ℝ) * π) = F s 0) ∧
  ∃ a α : ℝ, a ≠ 0 ∧ ∀ t, F 0 t = a * cos ((k:ℝ)*t - α)

/-- Combine two signals into a complex trace at fixed scale, traversing one positive turn. -/
def tracePair (F G : Signal) (s : ℝ) (t : I) : ℂ :=
  ⟨F s (((2 : ℕ) : ℝ) * π*t), G s (((2 : ℕ) : ℝ) * π*t)⟩
end ForgetDB.Harmonics.Signed.Gichev
end
end

section
noncomputable section
namespace ForgetDB.Harmonics.Signed
open MvPolynomial Finset Filter Topology
open scoped ContDiff

/-- Three-dimensional Euclidean space over the reals. -/
abbrev Space := EuclideanSpace ℝ (Fin 3)

/-- The real unit sphere. Opposite points are distinct. -/
abbrev Sphere := Metric.sphere (0 : Space) 1

/-- A homogeneous polynomial of degree n annihilated by the ordinary Laplacian. This predicate allows the zero polynomial. -/
def Harmonic (n : ℕ) (f : Form) : Prop :=
  f.IsHomogeneous n ∧ ∑ i, pderiv i (pderiv i f) = 0

/-- Evaluate the polynomial on the three coordinates of a unit vector. -/
def value (f : Form) (z : Sphere) : ℝ := eval (EuclideanSpace.equiv (Fin 3) ℝ z.val) f

/-- All common real zeros on the unit sphere, with no regularity or finiteness hypothesis. -/
abbrev SphereZero (f g : Form) := {z : Sphere // value f z = 0 ∧ value g z = 0}

/-- Taylor polynomial in two variables at p in the affine chart. -/
def translated (p : Point) (f : Form) : MvPolynomial (Fin 2) ℝ :=
  aeval ![X 0 + C p.1, X 1 + C p.2, 1] f

/-- Least total degree of a nonzero translated monomial. The infimum of an empty subset of the naturals is zero. -/
def orderAt (p : Point) (f : Form) : ℕ :=
  sInf {j : ℕ | ∃ d ∈ (translated p f).support, d.degree = j}

namespace Gichev
open unitInterval Real

/-- An ordered triple of coordinates. -/
abbrev Triple (K : Type) := Fin 3 → K

/-- Unit vector with colatitude s and longitude t in radians. -/
def polarPoint (s t : ℝ) : Triple ℝ := ![sin s*cos t,sin s*sin t,cos s]

/-- Trace of the two polynomial values along one turn about the north pole. -/
def polarTrace (f g : Form) (s : ℝ) (t : I) : ℂ :=
  ⟨eval (polarPoint s (((2 : ℕ) : ℝ) * π*t)) f,eval (polarPoint s (((2 : ℕ) : ℝ) * π*t)) g⟩

/-- For two positive frequencies, every defined winding at sufficiently small positive scale has absolute value at most their gcd. -/
theorem winding_gcd (F G : Signal) (k l : ℕ) (hf : Tone F k) (hg : Tone G l)
    (hk : 0 < k) (hl : 0 < l) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ d : ℤ, Winds (tracePair F G s) d → d.natAbs ≤ Nat.gcd k l := by sorry

/-- All unoriented tangent lines to smooth regular arcs in the nodal set. -/
def nodalLines (f : Form) (z : Sphere) : Set (Submodule ℝ Space) :=
  {L | ∃ γ : ℝ → Sphere, ∃ v : Space,
    γ 0 = z ∧ v ≠ 0 ∧ HasDerivAt (fun t => (γ t).val) v 0 ∧
    (∀ᶠ s in 𝓝 (0:ℝ), ContDiffAt ℝ ∞ (fun t => (γ t).val) s ∧ value f (γ s) = 0) ∧
    L = ℝ ∙ v}

/-- On a finite common zero set the sum of gcd weights is at least twice the common positive degree. -/
theorem sphere_gcd {n : ℕ} {f g : Form} (hn : 0 < n)
    (hf : Harmonic n f) (hg : Harmonic n g) [Finite (SphereZero f g)] :
    2*n ≤ ∑ᶠ z : SphereZero f g,
      Nat.gcd (Nat.card (nodalLines f z.val)) (Nat.card (nodalLines g z.val)) := by sorry

/-- The same inequality proved by the signature argument. Its type agrees with that of sphere_gcd. -/
theorem sphere_gcd_signature {n : ℕ} {f g : Form} (hn : 0 < n)
    (hf : Harmonic n f) (hg : Harmonic n g) [Finite (SphereZero f g)] :
    2*n ≤ ∑ᶠ z : SphereZero f g,
      Nat.gcd (Nat.card (nodalLines f z.val)) (Nat.card (nodalLines g z.val)) := by sorry

/-- If the branch counts at each common zero are coprime, a finite common zero set has at least 2n points. -/
theorem sphere_coprime_count {n : ℕ} {f g : Form} (hn : 0 < n)
    (hf : Harmonic n f) (hg : Harmonic n g) [Finite (SphereZero f g)]
    (hp : ∀ z : SphereZero f g, Nat.Coprime
       (Nat.card (nodalLines f z.val)) (Nat.card (nodalLines g z.val))) :
    2*n ≤ Nat.card (SphereZero f g) := by sorry

/-- For each positive degree a pair with just two zeros attains equality in the gcd sum. -/
theorem sphere_gcd_sharp {n : ℕ} (hn : 0 < n) :
    ∃ f g, Harmonic n f ∧ Harmonic n g ∧ Nat.card (SphereZero f g) = 2 ∧
      (∑ᶠ z : SphereZero f g,
        Nat.gcd (Nat.card (nodalLines f z.val)) (Nat.card (nodalLines g z.val))) = 2*n := by sorry

/-- For any two positive orders a pair in some common positive degree realizes the negative gcd as its index at the pole. -/
theorem sharp_orders (k l : ℕ) (hk : 0 < k) (hl : 0 < l) :
    ∃ (N : ℕ) (f g : Form), 0 < N ∧ Harmonic N f ∧ Harmonic N g ∧
      onChart f 0 = 0 ∧ onChart g 0 = 0 ∧ orderAt 0 f = k ∧ orderAt 0 g = l ∧
      ∀ᶠ s in 𝓝[>] (0:ℝ), Winds (polarTrace f g s) (-(Nat.gcd k l:ℤ)) := by sorry

/-- Theorem 1.1 with the two weights and the infinite case explicit. -/
theorem gichev_complete {n : ℕ} {f g : Form} (hn : 0 < n)
    (hf : Harmonic n f) (hg : Harmonic n g) :
    Infinite (SphereZero f g) ∨
    (Finite (SphereZero f g) ∧
     (∀ z : SphereZero f g,
       ((nodalLines f z.val).Finite ∧ 0 < Nat.card (nodalLines f z.val) ∧
           Nat.card (nodalLines f z.val) ≤ n) ∧
       ((nodalLines g z.val).Finite ∧ 0 < Nat.card (nodalLines g z.val) ∧
           Nat.card (nodalLines g z.val) ≤ n)) ∧
     (2*n ≤ ∑ᶠ z : SphereZero f g, Nat.gcd
       (Nat.card (nodalLines f z.val)) (Nat.card (nodalLines g z.val))) ∧
     ((∑ᶠ z : SphereZero f g, Nat.gcd
       (Nat.card (nodalLines f z.val)) (Nat.card (nodalLines g z.val))) ≤
       ∑ᶠ z : SphereZero f g, Nat.card (nodalLines f z.val) * Nat.card (nodalLines g z.val)) ∧
     (2*n ≤ ∑ᶠ z : SphereZero f g,
       Nat.card (nodalLines f z.val) * Nat.card (nodalLines g z.val))) := by sorry

end Gichev
end ForgetDB.Harmonics.Signed
end
end

section
noncomputable section
namespace ForgetDB.Harmonics.Signed.Gichev.Spectrum
open Filter Topology unitInterval Real InnerProductSpace

/-- Unit complex number with the given angle in radians. -/
def phase (x : ℝ) : ℂ := Complex.exp (x * Complex.I)

/-- Point at radius r and angle x in complex coordinates. -/
def rayPt (r x : ℝ) : ℂ := r * phase x

/-- Real homogeneous harmonic model given by the imaginary part of a complex monomial. -/
def piece (i : ℕ) (c z : ℂ) : ℝ := (z^i * c).im

/-- A real harmonic germ vanishing at zero whose radial limits after division by r^k give the specified model in every direction. -/
def Leading (u : ℂ → ℝ) (k : ℕ) (c : ℂ) : Prop :=
  HarmonicAt u 0 ∧ u 0 = 0 ∧
  ∀ x : ℝ, Tendsto (fun r : ℝ => u (rayPt r x) / r^k) (𝓝[>] 0) (𝓝 (piece k c (phase x)))

/-- Regard two real functions as the real and imaginary parts of one map. -/
def couple (u v : ℂ → ℝ) (z : ℂ) : ℂ := ⟨u z,v z⟩

/-- Counterclockwise parametrization of the circle with radius r, starting at angle zero. -/
def ringPt (r : ℝ) (t : I) := rayPt r (((2 : ℕ) : ℝ) * π*t)

/-- The winding is D on every sufficiently small positive circle. This includes avoidance of zero on those circles. -/
def LocalDegree (f : ℂ → ℂ) (D : ℤ) :=
  ∀ᶠ r in 𝓝[>] (0:ℝ), Winds (fun t => f (ringPt r t)) D

/-- The two prescribed leading forms occur for a pair of harmonic germs with local degree D. -/
def PairRange (k l : ℕ) (C E : ℂ) (D : ℤ) :=
  ∃ u v, Leading u k C ∧ Leading v l E ∧ LocalDegree (couple u v) D

/-- The two homogeneous model polynomials vanish in at least one common direction. -/
def SharedRay (k l : ℕ) (C E : ℂ) :=
  ∃ x, piece k C (phase x) = 0 ∧ piece l E (phase x) = 0

/-- With nonzero leading coefficients and a shared ray, the possible indices are zero and the signed divisors of the gcd. -/
theorem shared_spectrum {k l : ℕ} {C E : ℂ} {D : ℤ} (hk : k > 0) (hl : l > 0)
    (hc : C ≠ 0) (he : E ≠ 0) (h : SharedRay k l C E) :
    PairRange k l C E D ↔ D = 0 ∨ D.natAbs ∣ k.gcd l := by sorry

/-- With no shared ray and nonzero first coefficient, any realized index is zero or has magnitude equal to the gcd. -/
theorem separate_restriction {k l : ℕ} {C E : ℂ} {D : ℤ} (hk : k > 0) (hl : l > 0)
    (hc : C ≠ 0) (h : ¬SharedRay k l C E) (H : PairRange k l C E D) :
    D = 0 ∨ D.natAbs = k.gcd l := by sorry

/-- With no shared ray the leading forms force exactly one index. A zero second coefficient would give a shared ray. -/
theorem separate_unique {k l : ℕ} {C E : ℂ} (hk : k > 0) (hl : l > 0) (hc : C ≠ 0)
    (h : ¬SharedRay k l C E) : ∃! D, PairRange k l C E D := by sorry

/-- When the two nonzero leading coefficients may vary, precisely zero and the signed divisors of the gcd occur. -/
theorem all_planar_indices {k l : ℕ} {D : ℤ} (hk : k > 0) (hl : l > 0) :
    (∃ C E, C ≠ 0 ∧ E ≠ 0 ∧ PairRange k l C E D) ↔
      D = 0 ∨ D.natAbs ∣ k.gcd l := by sorry
end ForgetDB.Harmonics.Signed.Gichev.Spectrum
end
end

section
open MvPolynomial
noncomputable section
namespace Conic

/-- A real polynomial in three variables. Homogeneity and harmonicity are imposed separately. -/
abbrev Form := MvPolynomial (Fin 3) ℝ

/-- The sum of the three pure second partial derivatives in Cartesian coordinates. -/
def lap (p : Form) : Form := pderiv 0 (pderiv 0 p) + pderiv 1 (pderiv 1 p) + pderiv 2 (pderiv 2 p)

/-- There are two independent real harmonic quintics whose common zeros on the sphere escape every finite union of proper affine planes. -/
theorem not_circles : ∃ f g : Form, f.IsHomogeneous 5 ∧ g.IsHomogeneous 5 ∧ lap f = 0 ∧ lap g = 0 ∧
    LinearIndependent ℝ ![f, g] ∧
    ∀ P : Finset ((Fin 3 → ℝ) × ℝ), (∀ p ∈ P, p.1 ≠ 0) →
      ∃ z : Fin 3 → ℝ, z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2 = 1 ∧ eval z f = 0 ∧ eval z g = 0 ∧
        ∀ p ∈ P, p.1 0*z 0 + p.1 1*z 1 + p.1 2*z 2 ≠ p.2 := by sorry
end Conic
end
end
