module
public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
public import Mathlib.Analysis.Complex.Harmonic.Analytic
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Data.Sym.Card
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import Mathlib.LinearAlgebra.QuadraticForm.Real
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni
public import Mathlib.Probability.Distributions.Beta
public import Mathlib.Probability.Distributions.Gamma
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.RingTheory.Ideal.AssociatedPrime.Finiteness
public import Mathlib.RingTheory.MvPolynomial.EulerIdentity
public import Mathlib.RingTheory.RootsOfUnity.Complex
public import Mathlib.Topology.Algebra.MvPolynomial
public import Mathlib.Topology.Covering.FundamentalGroupCircle

-- Comparator reference only. Polar coordinates and the leading angular term.
@[expose] public section
noncomputable section
open Finset Filter Topology
open scoped ContDiff
namespace ForgetDB.Harmonics.Angular
open Polynomial
structure Coeff where
  a : ℝ
  b : ℝ
def det (a b : Coeff) : ℝ := a.a * b.b - a.b * b.a
def turn (a : Coeff) : Coeff := ⟨a.b, -a.a⟩
def v : ℝ[X] := 1 - X^2
def I (p : ℝ[X]) : ℝ := ∫ z in (-1:ℝ)..1, p.eval z
def radial (m : ℕ) (q : ℝ[X]) : ℝ := I (v^m * q^2)
def step (m : ℕ) (p : ℝ[X]) : ℝ[X] :=
  v * p.derivative - C (2 * ((m:ℝ) + 1)) * (X * p)
def raw : ℕ → ℕ → ℝ[X] :=
  Nat.rec (motive := fun _ => ℕ → ℝ[X]) (fun _ => 1)
    (fun _ previous m => step m (previous (m+1)))
def target (m : ℕ) : ℝ := if m = 0 then 2 else 4
def scale (d m : ℕ) : ℝ := Real.sqrt (target m / radial m (raw d m))
def base (d m : ℕ) : ℝ[X] := C (scale d m) * raw d m
end ForgetDB.Harmonics.Angular
namespace ForgetDB.Harmonics.Angular.Cartesian
open MvPolynomial
abbrev R := MvPolynomial (Fin 3) ℝ
abbrev x : R := X 0
abbrev y : R := X 1
def solid : ℕ → Coeff → R :=
  Nat.rec (motive := fun _ => Coeff → R) (fun a => C a.a)
    (fun _ previous a => x * previous a + y * previous (turn a))
end ForgetDB.Harmonics.Angular.Cartesian
