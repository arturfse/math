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

/-!
# Counting common zeros of spherical harmonics
The 45 statements correspond to Section 6 of the paper. The specified types and
the supporting definitions use only Mathlib. Each target has a proof hole here.
Solution imports the proved declarations in a separate environment.

The proof library is split across files. Lean names and reuses auxiliary
proofs separately in each file. The local instances named _proof_1 and
_proof_2 below reproduce those elementary proofs in one file. The explicit
coercions in the coordinate maps and inner products fix the same instances.
The only holes are the 45 statements selected in comparator.json.
-/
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
end ForgetDB.Harmonics.Angular.Cartesian
namespace ForgetDB.Harmonics.Signed
open MvPolynomial Real unitInterval MeasureTheory
abbrev Point := ℝ × ℝ
abbrev Form := MvPolynomial (Fin 3) ℝ
abbrev Space := EuclideanSpace ℝ (Fin 3)
abbrev Sphere := Metric.sphere (0 : Space) 1
end ForgetDB.Harmonics.Signed
namespace ForgetDB.Harmonics.Law
open Signed
structure Frames where
  axis : Sphere → Fin 3 → Space
  ortho : ∀ z, Orthonormal ℝ (axis z)
  north : ∀ z, axis z 2 = z.val
def inFrame (T : Frames) (z : Sphere) (f : Form) : Form :=
  MvPolynomial.aeval (fun i => ∑ j,
    MvPolynomial.C (T.axis z j i) * MvPolynomial.X j) f
end ForgetDB.Harmonics.Law
namespace ForgetDB.Harmonics.Angular.Cartesian
open MvPolynomial Signed
def frames : Law.Frames := by
  let e := EuclideanSpace.basisFun (Fin 3) ℝ
  let L (u : Sphere) := Submodule.reflection (ℝ ∙ (e 2 - u.val))ᗮ
  refine ⟨fun u => L u ∘ e, fun u => e.orthonormal.comp_linearIsometryEquiv (L u), ?_⟩
  intro u
  change L u (e 2) = u.val
  apply Submodule.reflection_sub
  rw [e.orthonormal.1]
  simp
end ForgetDB.Harmonics.Angular.Cartesian
namespace ForgetDB.Harmonics.Signed
open MvPolynomial Real unitInterval MeasureTheory
def Harmonic (n : ℕ) (f : Form) : Prop :=
  f.IsHomogeneous n ∧ ∑ i, pderiv i (pderiv i f) = 0
def area : Measure Sphere := (volume : Measure Space).toSphere
section
local instance value._proof_1 :
    type_of% (@RingHomInvPair.ids ℝ
      ((@RCLike.toDenselyNormedField ℝ Real.instRCLike).toNormedField.toField.toSemifield.toCommSemiring.toSemiring)) :=
  (@RingHomInvPair.ids ℝ
    ((@RCLike.toDenselyNormedField ℝ Real.instRCLike).toNormedField.toField.toSemifield.toCommSemiring.toSemiring))
def value (f : Form) (z : Sphere) : ℝ :=
  eval (@DFunLike.coe
    (@ContinuousLinearEquiv _ _ _ _ _ _ value._proof_1 value._proof_1 _ _ _ _ _ _ _ _)
    (EuclideanSpace ℝ (Fin 3)) _ _ (EuclideanSpace.equiv (Fin 3) ℝ) z.val) f
end
def average (f : Form) : ℝ := (area.real Set.univ)⁻¹ * ∫ z, value f z ∂area
def affine (p : Point) : Fin 3 → ℝ := ![p.1, p.2, 1]
def onChart (f : Form) (p : Point) : ℝ := eval (affine p) f
def translated (p : Point) (f : Form) : MvPolynomial (Fin 2) ℝ :=
  aeval ![X 0 + C p.1, X 1 + C p.2, 1] f
def orderAt (p : Point) (f : Form) : ℕ :=
  sInf {j : ℕ | ∃ d ∈ (translated p f).support, d.degree = j}
abbrev SphereZero (f g : Form) := {z : Sphere // value f z = 0 ∧ value g z = 0}
def coords := EuclideanSpace.equiv (Fin 3) ℝ
section
local instance pointOf._proof_1 :
    type_of% (@RingHomInvPair.ids ℝ
      ((@RCLike.toDenselyNormedField ℝ Real.instRCLike).toNormedField.toField.toSemifield.toCommSemiring.toSemiring)) :=
  (@RingHomInvPair.ids ℝ
    ((@RCLike.toDenselyNormedField ℝ Real.instRCLike).toNormedField.toField.toSemifield.toCommSemiring.toSemiring))
local instance pointOf._proof_2 : @NeZero ℕ (@Zero.ofOfNat0 ℕ _) (2+1) := @Nat.instNeZeroSucc 2
def pointOf (z : Sphere) : Point :=
  let v := (@DFunLike.coe
    (@ContinuousLinearEquiv _ _ _ _ _ _ pointOf._proof_1 pointOf._proof_1 _ _ _ _ _ _ _ _)
    (EuclideanSpace ℝ (Fin 3)) _ _ coords z.val)
  (v 0 / v 2, v 1 / v 2)
def NoRealInfinity (f g : Form) : Prop :=
  ∀ z : SphereZero f g, (@DFunLike.coe
    (@ContinuousLinearEquiv _ _ _ _ _ _ pointOf._proof_1 pointOf._proof_1 _ _ _ _ _ _ _ _)
    (EuclideanSpace ℝ (Fin 3)) _ _ coords z.val.val) 2 ≠ 0
end
def multiplicity {f g : Form} (z : SphereZero f g) : ℕ :=
  orderAt (pointOf z.val) f * orderAt (pointOf z.val) g
def sgn (x : ℝ) : ℤ := if 0 < x then 1 else if x < 0 then -1 else 0
def count {P : Type} [Fintype P] («ω» : P → ℝ) (d : P → ℤ) : ℤ :=
  (∑ p, |d p|) - 2 * ∑ p ∈ univ.filter (fun p => «ω» p * (d p : ℝ) ≤ 0), |d p|
local instance instFactLtRealOfNatHMulPi_forgetDB : Fact (0 < 2 * π) := ⟨two_pi_pos⟩
structure Boundary where
  path : C(I, ℂ)
  closes : path 1 = path 0
  avoids : ∀ t, path t ≠ 0
def Boundary.angle (γ : Boundary) :
    Path ((γ.path 0).arg : Real.Angle) ((γ.path 0).arg : Real.Angle) where
  toFun t := ((γ.path t).arg : Real.Angle)
  continuous_toFun := continuous_iff_continuousAt.mpr fun t =>
    (Complex.continuousAt_arg_coe_angle (γ.avoids t)).comp γ.path.continuous.continuousAt
  source' := rfl
  target' := by rw [γ.closes]
def Boundary.degree (γ : Boundary) : ℤ :=
  AddCircle.windingNumber (p := 2 * π) (.of (.mk γ.angle))
section
local instance jacobian._proof_1 : @NeZero ℕ (@Zero.ofOfNat0 ℕ _) (2+1) := @Nat.instNeZeroSucc 2
def jacobian (f g : Form) (p : Point) : ℝ :=
  onChart (pderiv 0 f) p * onChart (pderiv 1 g) p -
  onChart (pderiv 1 f) p * onChart (pderiv 0 g) p
end
section
local instance around._proof_1 : Nat.AtLeastTwo (1+1) := @Nat.instAtLeastTwoHAddOfNat 1 (@Nat.instNeZeroSucc 0)
def around (p : Point) (r : ℝ) (t : I) : Point :=
  (p.1 + r * cos (2 * π * t), p.2 + r * sin (2 * π * t))
end
def pairAt (f g : Form) (p : Point) : ℂ := ⟨onChart f p, onChart g p⟩
theorem onChart_continuous (f : Form) : Continuous (onChart f) := by
  apply (MvPolynomial.continuous_eval f).comp
  apply continuous_pi
  intro i
  fin_cases i <;> simp [affine] <;> fun_prop
theorem around_continuous (p : Point) (r : ℝ) : Continuous (around p r) := by
  unfold around
  fun_prop
def circle (f g : Form) (p : Point) (r : ℝ)
    (h : ∀ t, pairAt f g (around p r t) ≠ 0) : Boundary where
  path := ⟨fun t => pairAt f g (around p r t), by
    let u := (onChart_continuous f).comp (around_continuous p r)
    let v := (onChart_continuous g).comp (around_continuous p r)
    have hcont := (Complex.continuous_ofReal.comp u).add
      ((Complex.continuous_ofReal.comp v).mul (continuous_const (y := Complex.I)))
    refine hcont.congr ?_
    intro t
    exact Complex.re_add_im (pairAt f g (around p r t))⟩
  closes := by simp [around, Real.cos_two_pi, Real.sin_two_pi]
  avoids := h
structure Rows (n : ℕ) (f g : Form) (p : Point) where
  a : Form
  b : Form
  c : Form
  d : Form
  ha : a.IsHomogeneous (n - 1)
  hb : b.IsHomogeneous (n - 1)
  hc : c.IsHomogeneous (n - 1)
  hd : d.IsHomogeneous (n - 1)
  first : f = a * (X 0 - C p.1 * X 2) + b * (X 1 - C p.2 * X 2)
  second : g = c * (X 0 - C p.1 * X 2) + d * (X 1 - C p.2 * X 2)
def Rows.det {n : ℕ} {f g : Form} {p : Point} (D : Rows n f g p) : Form := D.a * D.d - D.b * D.c
abbrev QuotientSpace (n : ℕ) := Fin (n * n) → ℝ
structure Chart (P : Type) (n : ℕ) (f g : Form) where
  center : P → Point
  distinct : Function.Injective center
  roots : ∀ q, onChart f q = 0 ∧ onChart g q = 0 ↔ ∃ i, q = center i
  radius : P → ℝ
  positive : ∀ i, 0 < radius i
  separated : ∀ i j, i ≠ j →
    radius i ^ 2 < ((center j).1 - (center i).1) ^ 2 + ((center j).2 - (center i).2) ^ 2
  rows : ∀ i, Rows n f g (center i)
variable {P : Type} {n : ℕ} {f g : Form}
theorem Chart.avoids (D : Chart P n f g) (i : P) (t : I) :
    pairAt f g (around (D.center i) (D.radius i) t) ≠ 0 := by
  intro he
  let q := around (D.center i) (D.radius i) t
  have hf : onChart f q = 0 := congrArg Complex.re he
  have hg : onChart g q = 0 := congrArg Complex.im he
  obtain ⟨j, hj⟩ := (D.roots q).mp ⟨hf, hg⟩
  have hd : (q.1 - (D.center i).1) ^ 2 + (q.2 - (D.center i).2) ^ 2 = D.radius i ^ 2 := by
    simp only [q, around, add_sub_cancel_left, mul_pow]
    rw [← mul_add, Real.cos_sq_add_sin_sq, mul_one]
  rw [hj] at hd
  by_cases h : i = j
  · subst j
    simpa [ne_of_gt (D.positive i)] using hd.symm
  · exact (D.separated i j h).ne hd.symm
def Chart.boundary (D : Chart P n f g) (i : P) : Boundary :=
  circle f g (D.center i) (D.radius i) (D.avoids i)
def Chart.moment (D : Chart P n f g) (i : P) : ℝ := average (D.rows i).det
def Chart.degree (D : Chart P n f g) (i : P) : ℤ := (D.boundary i).degree
def Division.pt {K : Type} [NormedField K] (p : K × K) : Fin 3 → K := ![p.1,p.2,1]
abbrev slice (d : ℕ) := homogeneousSubmodule (Fin 3) ℝ d
def Slice.low (n m : ℕ) : Submodule ℝ Form := if n ≤ m then slice (m-n) else ⊥
def deformation (f F : Form) (t : ℝ) : Form := f + C t * F
structure Motion (n m : ℕ) (f g F G : Form) where
  reduce : ℝ → Form →ₗ[ℝ] QuotientSpace n
  continuous : ∀ p, Continuous (fun t => reduce t p)
  covers : ∀ z, ∃ p, p.IsHomogeneous m ∧ reduce 0 p = z
  exact_kernel : ∀ᶠ t in 𝓝 (0:ℝ), ∀ p : Form, p.IsHomogeneous m →
    (reduce t p = 0 ↔ ∃ a b : Slice.low n m,
      p = a.val * deformation f F t + b.val * deformation g G t)
open scoped ComplexConjugate
open Division (pt)
abbrev CPoint := ℂ × ℂ
def realPoint (p : Point) : CPoint := (p.1,p.2)
def conjugate (z : CPoint) : CPoint := (conj z.1, conj z.2)
def atC (z : CPoint) : Form →ₐ[ℝ] ℂ := aeval (pt z)
section
local instance jacC._proof_1 : @NeZero ℕ (@Zero.ofOfNat0 ℕ _) (2+1) := @Nat.instNeZeroSucc 2
def jacC (f g : Form) (z : CPoint) : ℂ :=
  atC z (pderiv 0 f) * atC z (pderiv 1 g) - atC z (pderiv 1 f) * atC z (pderiv 0 g)
end
def SimpleAt (f g : Form) (z : CPoint) : Prop :=
  atC z f = 0 ∧ atC z g = 0 ∧ jacC f g z ≠ 0
abbrev RootIndex (r c : ℕ) := Fin r ⊕ Fin c × Bool
def rootAt {r c : ℕ} (x : Fin r → Point) (y : Fin c → CPoint) : RootIndex r c → CPoint :=
  Sum.elim (fun i => realPoint (x i)) (fun z => if z.2 then y z.1 else conjugate (y z.1))
structure Simple (n : ℕ) (f g : Form) where
  nr : ℕ
  nc : ℕ
  size : n*n = nr + 2*nc
  real : Fin nr → Point
  pair : Fin nc → CPoint
  distinct : Function.Injective (rootAt real pair)
  simple : ∀ i, SimpleAt f g (rootAt real pair i)
def Nearby {P : Type} [DecidableEq P] {n : ℕ} {f g : Form}
    (D : Chart P n f g) (F G : Form) : Prop :=
  ∀ ε > 0, ∃ t : ℝ, |t| < ε ∧
    ∃ (S : Simple n (deformation f F t) (deformation g G t)) (parent : Fin S.nr → P),
      (∀ i, dist (S.real i) (D.center (parent i)) < ε) ∧
      ∀ j, D.degree j = ∑ i ∈ univ.filter (fun i => parent i = j),
        sgn (jacobian (deformation f F t) (deformation g G t) (S.real i))
end ForgetDB.Harmonics.Signed
namespace ForgetDB.Harmonics.Angular.Cartesian
open MvPolynomial Signed
section
local instance x._proof_1 : @NeZero ℕ (@Zero.ofOfNat0 ℕ _) (2+1) := @Nat.instNeZeroSucc 2
abbrev x : R := X 0
abbrev y : R := X 1
def solid : ℕ → Coeff → R :=
  Nat.rec (motive := fun _ => Coeff → R) (fun a => C a.a)
    (fun _ previous a => x * previous a + y * previous (turn a))
end
def move (L : Space ≃ₗᵢ[ℝ] Space) (u : Sphere) : Sphere :=
  ⟨L u.val, by
    have hu := u.property
    rw [Metric.mem_sphere, dist_zero_right] at hu ⊢
    rw [L.norm_map, hu]⟩
def axes (e : Fin 3 → Space) (i : Fin 3) : R :=
  ∑ j, C (e j i) * X j
def frameBasis (e : Fin 3 → Space) (he : Orthonormal ℝ e) :
    OrthonormalBasis (Fin 3) ℝ Space :=
  OrthonormalBasis.mk he
    (he.linearIndependent.span_eq_top_of_card_eq_finrank' (by simp [Signed.Space])).ge
end ForgetDB.Harmonics.Angular.Cartesian
namespace ForgetDB.Harmonics.Signed
open Angular.Cartesian
def axesRotation (T : Law.Frames) (u : Sphere) := (frameBasis _ (T.ortho u)).repr
end ForgetDB.Harmonics.Signed
namespace ForgetDB.Harmonics.Signed.Gichev
variable {P : Type} {n : ℕ} {f g : Form}
def Chain [Fintype P] (D : Chart P n f g) : Prop :=
  let k := fun i => orderAt (D.center i) f
  let l := fun i => orderAt (D.center i) g
  (n : ℤ) ≤ count D.moment D.degree ∧
  count D.moment D.degree ≤ ∑ i, |D.degree i| ∧
  (∑ i, |D.degree i|) ≤ ∑ i, ((min (k i) (l i) : ℕ) : ℤ) ∧
  (∑ i, ((min (k i) (l i) : ℕ) : ℤ)) ≤ ∑ i, (k i : ℤ) * l i ∧
  2 * n ≤ ∑ᶠ z : SphereZero f g, multiplicity z
theorem signed_bound [Fintype P] (hn : 0 < n) (hf : Harmonic n f) (hg : Harmonic n g)
    (hi : NoRealInfinity f g) (D : Chart P n f g) : Chain D := by sorry
end ForgetDB.Harmonics.Signed.Gichev
namespace ForgetDB.Harmonics.Signed.Gichev
open MvPolynomial unitInterval Real Angular.Cartesian
open Angular (Coeff)
abbrev Triple (K : Type) := Fin 3 → K
section
local instance Winds._proof_1 : Nat.AtLeastTwo (1+1) := @Nat.instAtLeastTwoHAddOfNat 1 (@Nat.instNeZeroSucc 0)
def Winds (f : I → ℂ) (d : ℤ) : Prop :=
  (∀ t, f t ≠ 0) ∧ ∃ a : I → ℝ, Continuous a ∧ a 1 - a 0 = d * (2*π) ∧
     ∀ t, (a t : Real.Angle) = ((f t).arg : Real.Angle)
end
def cross (a b : ℂ) := a.re*b.im-a.im*b.re
def localOrder (f : Form) (u : Sphere) := orderAt 0 (Law.inFrame frames u f)
def polarPoint (s t : ℝ) : Triple ℝ := ![sin s*cos t, sin s*sin t, cos s]
def Graph (H : ℝ → ℝ → ℝ) (t : ℝ) (φ : ℝ → ℝ) : Prop :=
  φ 0 = t ∧ DifferentiableAt ℝ φ 0 ∧
  ∀ᶠ w : ℝ × ℝ in 𝓝 (0,t), w.1 ≠ 0 → (H w.1 w.2 = 0 ↔ φ w.1 = w.2)
section
theorem poleRay._proof_1 (s t : ℝ) :
    @Membership.mem Space (Set Space) _ Sphere (coords.symm (polarPoint s t)) := by
    rw [Metric.mem_sphere,dist_zero_right,← sq_eq_sq₀ (norm_nonneg _) zero_le_one,
      EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_three]
    change (sin s*cos t)^2+(sin s*sin t)^2+cos s^2=1^2
    rw [mul_pow,mul_pow,← mul_add,cos_sq_add_sin_sq,mul_one,sin_sq_add_cos_sq,one_pow]
local instance poleRay._proof_2 :
    type_of% (@RingHomInvPair.ids ℝ
      ((@RCLike.toDenselyNormedField ℝ Real.instRCLike).toNormedField.toField.toSemifield.toCommSemiring.toSemiring)) :=
  (@RingHomInvPair.ids ℝ
    ((@RCLike.toDenselyNormedField ℝ Real.instRCLike).toNormedField.toField.toSemifield.toCommSemiring.toSemiring))
def poleRay (s t : ℝ) : Sphere :=
  ⟨(@DFunLike.coe
    (@ContinuousLinearEquiv _ _ _ _ _ _ poleRay._proof_2 poleRay._proof_2 _ _ _ _ _ _ _ _)
    (Fin 3 → ℝ) _ _
    (@ContinuousLinearEquiv.symm _ _ (_) (_) _ _ poleRay._proof_2 poleRay._proof_2
      _ (_) (_) _ (_) (_) (_) (_) coords) (polarPoint s t)), poleRay._proof_1 s t⟩
def ray (z : Sphere) (s t : ℝ) : Sphere :=
  move (@LinearIsometryEquiv.symm _ _ _ (EuclideanSpace ℝ (Fin 3)) (_) (_) _ _
    poleRay._proof_2 poleRay._proof_2 (_) (_) (_) (_) (axesRotation frames z) : _) (poleRay s t)
end
def alongRay (f : Form) (z : Sphere) (s t : ℝ) := value f (ray z s t)
def Directions (f : Form) (z : Sphere) : Set ℝ :=
  {t | t ∈ Set.Ico (0:ℝ) π ∧ ∃ φ, Graph (alongRay f z) t φ}
def branches (f : Form) (z : Sphere) := Nat.card (Directions f z)
theorem branches_order {n : ℕ} {f : Form} {z : Sphere} (hf : Harmonic n f) (hn : f ≠ 0) (hz : value f z = 0) :
    (Directions f z).Finite ∧ branches f z = localOrder f z := by sorry
def nodalLines (f : Form) (z : Sphere) : Set (Submodule ℝ Space) :=
  {L | ∃ γ : ℝ → Sphere, ∃ v : Space,
    γ 0 = z ∧ v ≠ 0 ∧ HasDerivAt (fun t => (γ t).val) v 0 ∧
    (∀ᶠ s in 𝓝 (0:ℝ), ContDiffAt ℝ ∞ (fun t => (γ t).val) s ∧ value f (γ s) = 0) ∧
    L = ℝ ∙ v}
theorem line_count {f : Form} {z : Sphere} {n : ℕ} (hf : Harmonic n f) (hfn : f ≠ 0) (hz : value f z = 0) :
    (nodalLines f z).Finite ∧ Nat.card (nodalLines f z) = branches f z := by sorry
abbrev Signal := ℝ → ℝ → ℝ
def Tone (F : Signal) (k : ℕ) : Prop :=
  ContDiff ℝ 1 (Function.uncurry F) ∧
  (∀ᶠ s in 𝓝[>] (0:ℝ), F s (((2 : ℕ) : ℝ) * π) = F s 0) ∧
  ∃ a α : ℝ, a ≠ 0 ∧ ∀ t, F 0 t = a * cos ((k:ℝ)*t - α)
def tracePair (F G : Signal) (s : ℝ) (t : I) : ℂ :=
  ⟨F s (((2 : ℕ) : ℝ) * π*t), G s (((2 : ℕ) : ℝ) * π*t)⟩
theorem winding_gcd (F G : Signal) (k l : ℕ) (hf : Tone F k) (hg : Tone G l)
    (hk : 0 < k) (hl : 0 < l) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ d : ℤ, Winds (tracePair F G s) d → d.natAbs ≤ Nat.gcd k l := by sorry
def polarTrace (f g : Form) (s : ℝ) (t : I) : ℂ :=
  ⟨eval (polarPoint s (((2 : ℕ) : ℝ) * π*t)) f,eval (polarPoint s (((2 : ℕ) : ℝ) * π*t)) g⟩
theorem sharp_orders (k l : ℕ) (hk : 0 < k) (hl : 0 < l) :
    ∃ (N : ℕ) (f g : Form), 0 < N ∧ Harmonic N f ∧ Harmonic N g ∧
      onChart f 0 = 0 ∧ onChart g 0 = 0 ∧ orderAt 0 f = k ∧ orderAt 0 g = l ∧
      ∀ᶠ s in 𝓝[>] (0:ℝ), Winds (polarTrace f g s) (-(Nat.gcd k l:ℤ)) := by sorry
variable {n : ℕ} {f g : Form}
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
theorem sphere_gcd (hn : 0 < n) (hf : Harmonic n f) (hg : Harmonic n g)
    [Finite (SphereZero f g)] :
    2*n ≤ ∑ᶠ z : SphereZero f g,
      Nat.gcd (Nat.card (nodalLines f z.val)) (Nat.card (nodalLines g z.val)) := by sorry
theorem sphere_gcd_signature (hn : 0 < n) (hf : Harmonic n f) (hg : Harmonic n g)
    [Finite (SphereZero f g)] :
    2*n ≤ ∑ᶠ z : SphereZero f g,
      Nat.gcd (Nat.card (nodalLines f z.val)) (Nat.card (nodalLines g z.val)) := by sorry
theorem sphere_coprime_count (hn : 0 < n) (hf : Harmonic n f) (hg : Harmonic n g)
    [Finite (SphereZero f g)]
    (hp : ∀ z : SphereZero f g,
      Nat.Coprime (Nat.card (nodalLines f z.val)) (Nat.card (nodalLines g z.val))) :
    2*n ≤ Nat.card (SphereZero f g) := by sorry
theorem sphere_minimum (hn : 0 < n) (hf : Harmonic n f) (hg : Harmonic n g)
    [Finite (SphereZero f g)] :
    2*n ≤ ∑ᶠ z : SphereZero f g,
      min (Nat.card (nodalLines f z.val)) (Nat.card (nodalLines g z.val)) := by sorry
theorem sphere_gcd_sharp (hn : 0 < n) :
    ∃ f g, Harmonic n f ∧ Harmonic n g ∧ Nat.card (SphereZero f g) = 2 ∧
      (∑ᶠ z : SphereZero f g,
        Nat.gcd (Nat.card (nodalLines f z.val)) (Nat.card (nodalLines g z.val))) = 2*n := by sorry
theorem two_zeros_iff (hn : 0 < n) (hf : Harmonic n f) (hg : Harmonic n g) :
    Nat.card (SphereZero f g) = 2 ↔
      ∃ (p : Sphere) (a b : Coeff), Angular.det a b ≠ 0 ∧
        Law.inFrame frames p f = solid n a ∧ Law.inFrame frames p g = solid n b := by sorry
theorem equality_signs {P : Type} [Fintype P]
    (hn : 0 < n) (hf : Harmonic n f) (hg : Harmonic n g)
    (hi : NoRealInfinity f g) (D : Chart P n f g)
    (he : (∑ᶠ z : SphereZero f g,
      Nat.gcd (Nat.card (nodalLines f z.val)) (Nat.card (nodalLines g z.val))) = 2*n) :
    ∀ i, |D.degree i| = (Nat.gcd (orderAt (D.center i) f) (orderAt (D.center i) g) : ℤ)
      ∧ 0 < D.moment i * D.degree i := by sorry
namespace Projective
def anti (z : Sphere) : Sphere :=
  ⟨-z.val,by simp⟩
def point (z : Sphere) : Set Sphere := {z,anti z}
abbrev Zeros (f g : Form) := ↥(Set.range (fun z : SphereZero f g => point z.val))
def representative (p : Zeros f g) : SphereZero f g :=
  Classical.choose p.property
def weight (p : Zeros f g) : ℕ :=
  Nat.gcd (Nat.card (nodalLines f (representative p).val))
    (Nat.card (nodalLines g (representative p).val))
theorem projective_gcd (hn : 0 < n) (he : Even n) (hf : Harmonic n f) (hg : Harmonic n g)
    [Finite (Zeros f g)] : n ≤ ∑ᶠ p : Zeros f g, weight p := by sorry
theorem one_iff (hn : 0 < n) (he : Even n) (hf : Harmonic n f) (hg : Harmonic n g) :
    Nat.card (Zeros f g) = 1 ↔
      ∃ (p : Sphere) (a b : Coeff), Angular.det a b ≠ 0 ∧
        Law.inFrame frames p f = solid n a ∧ Law.inFrame frames p g = solid n b := by sorry
end Projective
def Differential (f : Form) (z : Sphere) (A : Space →L[ℝ] ℝ) :=
  ∃ F : Space → ℝ, (∀ a : Sphere, F a.val = value f a) ∧ HasFDerivAt F A z.val
section
local instance TransverseAt._proof_1 : Nat.AtLeastTwo (1+1) := @Nat.instAtLeastTwoHAddOfNat 1 (@Nat.instNeZeroSucc 0)
def TransverseAt (f g : Form) (z : Sphere) :=
  ∃ A B, Differential f z A ∧ Differential g z B ∧
    ∀ v, @Inner.inner ℝ Space (@InnerProductSpace.toInner ℝ Space _
        (@PiLp.seminormedAddCommGroup 2 (Fin 3) (fun _ => ℝ) _ _
          (fun i => @NormedAddCommGroup.toSeminormedAddCommGroup ℝ Real.normedAddCommGroup)) _)
        z.val v = 0 → A v = 0 → B v = 0 → v = 0
end
def complexPair (p q : Form) : Set (Fin 3 → ℂ) :=
  {w | (∑ i, w i ^ 2) = 1 ∧ eval₂Hom Complex.ofRealHom w p = 0 ∧
    eval₂Hom Complex.ofRealHom w q = 0}
end ForgetDB.Harmonics.Signed.Gichev
namespace ForgetDB.Harmonics.Signed.Gichev.ELK
open MvPolynomial Module
variable {n m : ℕ} {f g h : Form} {a b : ℝ} {F G : Form} {P : Type}
abbrev relations (f g : Form) := Ideal.span ({f,g} : Set Form)
section
local instance Plane._proof_1 : @NeZero ℕ (@Zero.ofOfNat0 ℕ _) (2+1) := @Nat.instNeZeroSucc 2
def Plane (u v : ℝ) : Form := X 2 + C u * X 0 + C v * X 1
end
def Regular (f g h : Form) : Prop :=
  ∀ p : Form, h * p ∈ relations f g → p ∈ relations f g
structure SectionData (n : ℕ) (f g : Form) (a b : ℝ) : Prop where
  hn : 0 < n
  hf : f.IsHomogeneous n
  hg : g.IsHomogeneous n
  f0 : f ≠ 0
  g0 : g ≠ 0
  fg : IsRelPrime f g
  reg : Regular f g (Plane a b)
abbrev SpaceA := QuotientSpace
structure Lift (n m : ℕ) (f g : Form) where
  red : Form →ₗ[ℝ] SpaceA n
  give : SpaceA n →ₗ[ℝ] Form
  degree : ∀ x, (give x).IsHomogeneous m
  section_eq : ∀ x, red (give x) = x
  exact_eq : ∀ p : Form, p.IsHomogeneous m → (red p = 0 ↔ p ∈ relations f g)
structure ProductData (B : Lift n m f g) (h F G : Form) where
  scale : ℝ → ℝ
  reduce : ℝ → Form →ₗ[ℝ] (SpaceA n)
  atZero : scale 0 = 1
  cont : Continuous scale
  continuous : ∀ p : Form, Continuous fun t => reduce t p
  relation : ∀ t (p : Form), p.IsHomogeneous (m+m) →
    scale t • p - h^m * B.give (reduce t p) ∈ relations (deformation f F t) (deformation g G t)
def form {B : Lift n m f g} (K : ProductData B h F G) (L : Dual ℝ (SpaceA n)) : LinearMap.BilinForm ℝ (SpaceA n) :=
  LinearMap.mk₂ ℝ (fun x y => L (K.reduce 0 (B.give x * B.give y)))
    (by intros;simp [add_mul]) (by intros;simp)
    (by intros;simp [mul_add]) (by intros;simp)
abbrev MatrixForm (V : Type) [AddCommGroup V] [Module ℝ V] := LinearMap.BilinForm ℝ V
def Positive {A : Type} [AddCommGroup A] [Module ℝ A] (q : MatrixForm A) (k : ℕ) :=
  ∃ E : (Fin k → ℝ) →ₗ[ℝ] A, ∀ x, x ≠ 0 → 0 < q (E x) (E x)
def HasSignature {A : Type} [AddCommGroup A] [Module ℝ A] (q : MatrixForm A) (s : ℤ) :=
  ∃ r t : ℕ, r+t = finrank ℝ A ∧ s = (r:ℤ)-t ∧ Positive q r ∧ Positive (-q) t
abbrev top (n : ℕ) := n-1+(n-1)
def weights (D : Chart P n f g) (B : Lift n (top n) f g) (L : Dual ℝ (SpaceA n)) (i : P) :=
  L (B.red (D.rows i).det)
def degreeSum [Fintype P] (w : P → ℝ) (d : P → ℤ) := ∑ i, sgn (w i)*d i
theorem elk_formula [Fintype P] (D : Chart P n f g) [DecidableEq P]
    (hn : 0 < n) (hf : f.IsHomogeneous n) (hg : g.IsHomogeneous n)
    (hF : F.IsHomogeneous n) (hG : G.IsHomogeneous n) (near : Nearby D F G)
    (R : Motion n (top n) f g F G) (B : Lift n (top n) f g) (hR : B.red=R.reduce 0)
    (K : ProductData B h F G) (L : Dual ℝ (SpaceA n))
    (hL : ∀ i, weights D B L i ≠ 0) (hnd : Function.Injective (form K L)) :
    HasSignature (form K L) (degreeSum (weights D B L) D.degree) := by sorry
theorem moment_signature [Fintype P] (D : Chart P n f g) [DecidableEq P]
    (hn : 0 < n) (hf : Harmonic n f) (hg : Harmonic n g)
    (d : SectionData n f g a b)
    (hF : F.IsHomogeneous n) (hG : G.IsHomogeneous n) (near : Nearby D F G)
    (R : Motion n (top n) f g F G) (B : Lift n (top n) f g) (hR : B.red=R.reduce 0)
    (K : ProductData B (Plane a b) F G) :
    ∃ V : Dual ℝ (SpaceA n), HasSignature (form K V) (count D.moment D.degree) ∧
      Positive (form K V) (n*(n+1)/2) := by sorry
end ForgetDB.Harmonics.Signed.Gichev.ELK
open ForgetDB.Harmonics.Signed in
theorem sphere_two_distinct (n : ℕ) (hn : 0 < n) :
    (∀ p q, Harmonic n p → Harmonic n q → (2 : ℕ∞) ≤ ENat.card (SphereZero p q)) ∧
    ∃ p q, Harmonic n p ∧ Harmonic n q ∧ ENat.card (SphereZero p q) = 2 := by sorry
namespace OddZero
abbrev V (n : ℕ) := Fin n → ℝ
theorem odd_zero {m : ℕ} [NeZero m] (f : V (m+1) → V m) (hf : Continuous f) (ho : ∀ x, f (-x) = -f x) :
    ∃ x, x ≠ 0 ∧ f x = 0 := by sorry
end OddZero
namespace ForgetDB.Harmonics.Signed.Gichev.Higher
open MvPolynomial
abbrev Poly (ι : Type) := MvPolynomial ι ℂ
def Solid {ι : Type} [Fintype ι] (n : ℕ) (p : Poly ι) :=
  p.IsHomogeneous n ∧ ∑ i, pderiv i (pderiv i p) = 0
abbrev Vars (j : ℕ) := Fin 4 ⊕ Fin j
end ForgetDB.Harmonics.Signed.Gichev.Higher
namespace Extremal
open MvPolynomial ForgetDB.Harmonics.Signed.Gichev.Higher
variable {ι J : Type} [Fintype ι]
def val (p : Poly ι) (x : ι → ℝ) : ℝ := (eval (fun i => (x i : ℂ)) p).re
def Roots (p : J → Poly ι) (x : ι → ℝ) : Prop :=
  (∑ i, (x i)^2) = 1 ∧ ∀ j, val (p j) x = 0
abbrev Rows (j : ℕ) := Fin 3 ⊕ Fin j
abbrev Space (j : ℕ) := Vars j → ℝ
def Z {j : ℕ} (x : Space j) : ℂ := ⟨x (.inl 0),x (.inl 1)⟩
def axisPt (j : ℕ) : Space j := Pi.single (.inl 3) 1
def along (x v : ι → ℝ) (t : ℝ) := x + t • v
def Simple (p : J → Poly ι) (x : ι → ℝ) :=
  ∀ v : ι → ℝ, (∑ i, x i*v i)=0 →
    (∀ i, HasDerivAt (fun t => val (p i) (along x v t)) 0 0) → v = 0
def Harm (j n : ℕ) (p : Rows j → Poly (Vars j)) := ∀ i, Solid n (p i)
theorem sphere_min (j n : ℕ) (hn : 0 < n) :
    (Even n → ∃ p, Harm j n p ∧ ∀ x, ¬Roots p x) ∧
    (Odd n → (∀ p, Harm j n p → ∃ x, x ≠ -x ∧ Roots p x ∧ Roots p (-x)) ∧
      ∃ p, Harm j n p ∧ (∀ x, Roots p x ↔ x = axisPt j ∨ x = -axisPt j) ∧
         ∀ x, Roots p x → Simple p x) := by sorry
end Extremal
namespace Extremal.Cx
open MvPolynomial ForgetDB.Harmonics.Signed.Gichev.Higher
variable {ι J : Type}
section
local instance realPoly._proof_1 : Nat.AtLeastTwo (1+1) := @Nat.instAtLeastTwoHAddOfNat 1 (@Nat.instNeZeroSucc 0)
def realPoly (p : Poly ι) : Poly ι :=
  C ((2:ℂ)⁻¹) * (p + MvPolynomial.map (starRingEnd ℂ) p)
end
def common (p : J → Poly ι) : Set (ι → ℂ) := {z | ∀ j, eval z (realPoly (p j)) = 0}
def quadric [Fintype ι] (p : J → Poly ι) : Set (ι → ℂ) :=
  {z ∈ common p | ∑ i, (z i)^2 = 1}
abbrev Points (ι : Type) [Fintype ι] := {x : ι → ℝ // ∑ i, (x i)^2 = 1}
def restrict [Fintype ι] (p : Poly ι) (x : Points ι) := val p x.val
theorem sphere_min_complex (j n : ℕ) (hn : 0 < n) :
    (Even n → ∃ p, Harm j n p ∧ (quadric p).Finite ∧
      LinearIndependent ℝ (fun i => restrict (p i)) ∧ ∀ x, ¬Roots p x) ∧
    (Odd n → (∀ p, Harm j n p → ∃ x, x ≠ -x ∧ Roots p x ∧ Roots p (-x)) ∧
      ∃ p, Harm j n p ∧ (quadric p).Finite ∧
        LinearIndependent ℝ (fun i => restrict (p i)) ∧
        (∃ y, y ≠ -y ∧ ∀ x, Roots p x ↔ x = y ∨ x = -y) ∧
        ∀ x, Roots p x → Simple p x) := by sorry
end Extremal.Cx
namespace SplitRoots
open ForgetDB.Harmonics.Signed ForgetDB.Harmonics.Signed.Gichev
def minimum (n m : ℕ) := if n=m then 2*n else if Odd n ∧ Odd m then 2 else 0
def Achieves (n m c : ℕ) :=
  ∃ p q, Harmonic n p ∧ Harmonic m q ∧ Finite (SphereZero p q) ∧
    Nat.card (SphereZero p q) = c ∧ ∀ z : SphereZero p q, TransverseAt p q z.val
theorem sphere_table (n m : ℕ) (hn : 0 < n) :
    Achieves n m (minimum n m) ∧
    ∀ p q, Harmonic n p → Harmonic m q → ∀ [Finite (SphereZero p q)],
      (∀ z : SphereZero p q, TransverseAt p q z.val) →
        minimum n m ≤ Nat.card (SphereZero p q) := by sorry
namespace Joint
def GoodPair (n : ℕ) (u v : Form) :=
  Finite (SphereZero u v) ∧ Nat.card (SphereZero u v) = n ∧
    ∀ z : SphereZero u v, TransverseAt u v z.val
section
local instance RegularNodal._proof_1 : Nat.AtLeastTwo (1+1) := @Nat.instAtLeastTwoHAddOfNat 1 (@Nat.instNeZeroSucc 0)
def RegularNodal (u : Form) :=
  ∀ z : Sphere, value u z = 0 →
    ∃ (A : Space →L[ℝ] ℝ) (v : Space), Differential u z A ∧
      @Inner.inner ℝ Space (@InnerProductSpace.toInner ℝ Space _
        (@PiLp.seminormedAddCommGroup 2 (Fin 3) (fun _ => ℝ) _ _
          (fun i => @NormedAddCommGroup.toSeminormedAddCommGroup ℝ Real.normedAddCommGroup)) _)
        z.val v = 0 ∧ A v ≠ 0
end
theorem sphere_table_complex (n m : ℕ) (hn : 0 < n) (hm : 0 < m) :
    (∃ p q, Harmonic n p ∧ Harmonic m q ∧ (complexPair p q).Finite ∧
      LinearIndependent ℝ ![p,q] ∧ GoodPair (minimum n m) p q) ∧
    ∀ p q, Harmonic n p → Harmonic m q → (complexPair p q).Finite →
      (∀ z : SphereZero p q, TransverseAt p q z.val) →
        minimum n m ≤ Nat.card (SphereZero p q) := by sorry
theorem full_list {ι : Type} [Finite ι] (d : ι → ℕ) (h : ∀ i, 0 < d i) :
    ∃ p : ι → Form, (∀ i, Harmonic (d i) (p i)) ∧ (∀ i, RegularNodal (p i)) ∧
      (∀ i j, i ≠ j → GoodPair (minimum (d i) (d j)) (p i) (p j)) ∧
      (∀ i j k, i ≠ j → i ≠ k → j ≠ k →
        ∀ z, value (p i) z = 0 → value (p j) z = 0 → value (p k) z ≠ 0) ∧
      (∀ n, {i | d i = n}.ncard ≤ 2*n+1 → LinearIndepOn ℝ p {i | d i = n}) ∧
      (∀ n, {i | d i = n}.ncard = 2*n+1 →
        ∀ q, Harmonic n q → q ∈ Submodule.span ℝ (p '' {i | d i = n})) := by sorry
end Joint
end SplitRoots
namespace Conic
open MvPolynomial
abbrev Form := MvPolynomial (Fin 3) ℝ
end Conic
namespace Niven
open MvPolynomial Conic
local instance Q._proof_1 : @NeZero ℕ (@Zero.ofOfNat0 ℕ _) (2+1) := @Nat.instNeZeroSucc 2
def Q (a b c : ℝ) : Form := C a*X 0^2 + C b*X 1^2 + C c*X 2^2
end Niven
namespace Conic
open MvPolynomial
section
local instance lap._proof_1 : @NeZero ℕ (@Zero.ofOfNat0 ℕ _) (2+1) := @Nat.instNeZeroSucc 2
def lap (p : Form) : Form := pderiv 0 (pderiv 0 p) + pderiv 1 (pderiv 1 p) + pderiv 2 (pderiv 2 p)
def F (i : Fin 3) (α β a b c : ℝ) : Form :=
  X i * (C α * X 0 ^ 2 + C β * X 1 ^ 2 + X 2 ^ 2) * (C a * X 0 ^ 2 + C b * X 1 ^ 2 + C c * X 2 ^ 2)
end
section
local instance unit._proof_1 : @NeZero ℕ (@Zero.ofOfNat0 ℕ _) (2+1) := @Nat.instNeZeroSucc 2
def unit (z : Fin 3 → ℝ) := z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2 = 1
end
def zeroSet (f g : Form) : Set (Fin 3 → ℝ) :=
  {z | unit z ∧ eval z f = 0 ∧ eval z g = 0}
def isolated (S : Set (Fin 3 → ℝ)) := {v | v ∈ S ∧ ∀ᶠ u in 𝓝 v, u ∈ S → u = v}
abbrev Vec := Fin 3 → ℝ
section
local instance lin._proof_1 : @NeZero ℕ (@Zero.ofOfNat0 ℕ _) (2+1) := @Nat.instNeZeroSucc 2
def lin (u : Vec) : Form := C (u 0)*X 0 + C (u 1)*X 1 + C (u 2)*X 2
end
def Sections (S : Set Vec) : Prop :=
  ∃ A : Set (Vec × ℝ), A.Finite ∧ (∀ a ∈ A, a.1 ≠ 0) ∧
    ∀ z, z ∈ S ↔ unit z ∧ ∃ a ∈ A, eval z (lin a.1) = a.2
def Circular (S : Set Vec) := ∃ T B : Set Vec, Sections T ∧ B.Finite ∧ S = T ∪ B
theorem not_circles : ∃ f g : Form, f.IsHomogeneous 5 ∧ g.IsHomogeneous 5 ∧ lap f = 0 ∧ lap g = 0 ∧
    LinearIndependent ℝ ![f, g] ∧
    ∀ P : Finset ((Fin 3 → ℝ) × ℝ), (∀ p ∈ P, p.1 ≠ 0) →
      ∃ z : Fin 3 → ℝ, z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2 = 1 ∧ eval z f = 0 ∧ eval z g = 0 ∧
        ∀ p ∈ P, p.1 0 * z 0 + p.1 1 * z 1 + p.1 2 * z 2 ≠ p.2 := by sorry
theorem quintic_isolated :
    ∃ f g : Form, f.IsHomogeneous 5 ∧ g.IsHomogeneous 5 ∧ lap f = 0 ∧ lap g = 0 ∧
    LinearIndependent ℝ ![f,g] ∧ (isolated (zeroSet f g)).ncard = 14 ∧
    ∀ P : Finset ((Fin 3 → ℝ) × ℝ), (∀ p ∈ P, p.1 ≠ 0) →
      ∃ z ∈ zeroSet f g, ∀ p ∈ P, p.1 0*z 0 + p.1 1*z 1 + p.1 2*z 2 ≠ p.2 := by sorry
theorem circles_iff (n : ℕ) :
    (∀ f g : Form, f.IsHomogeneous n → g.IsHomogeneous n →
      lap f=0 → lap g=0 → LinearIndependent ℝ ![f,g] → Circular (zeroSet f g)) ↔ n ≤ 4 := by sorry
def A (a b : ℝ) := a*(3*a+b+5)
def Cc (a b : ℝ) := 7*a+b+1
def B (a b : ℝ) := -3*A a b - (3*a+b+6)*Cc a b
section
local instance U._proof_1 : @NeZero ℕ (@Zero.ofOfNat0 ℕ _) (2+1) := @Nat.instNeZeroSucc 2
def U (a b : ℝ) := F 0 a b (A a b) (B a b) (Cc a b)
def V (a b : ℝ) := F 1 a b (B b a) (A b a) (Cc b a)
end
structure Simple (a b c : ℝ) : Prop where
  na : a ≠ 0
  nb : b ≠ 0
  nc : c ≠ 0
  ab : a ≠ b
  ac : a ≠ c
  bc : b ≠ c
open ForgetDB.Harmonics.Signed (Space)
open ForgetDB.Harmonics.Angular.Cartesian (axes)
abbrev Frame := Fin 3 → Space
def rotate (e : Frame) : Form →ₐ[ℝ] Form := aeval (axes e)
namespace Five
open Real
open Niven (Q)
section
local instance plus._proof_1 : Nat.AtLeastTwo (1+1) := @Nat.instAtLeastTwoHAddOfNat 1 (@Nat.instNeZeroSucc 0)
def plus := 1+2*Real.sqrt 2
def minus := 1-2*Real.sqrt 2
def A₀ (s : ℝ) := (s+√(s^2+28*s+52))/2
def B₀ (s : ℝ) := (s-√(s^2+28*s+52))/2
end
def Ratio (a b c s : ℝ) :=
  (a/c=A₀ s ∧ b/c=B₀ s) ∨ (a/c=B₀ s ∧ b/c=A₀ s)
theorem necessary {w f g : Form}
    (hw : w.IsHomogeneous 2) (wn : w ≠ 0)
    (hf : f.IsHomogeneous 5) (hg : g.IsHomogeneous 5) (lf : lap f = 0) (lg : lap g = 0)
    (h : LinearIndependent ℝ ![f,g]) (dw : w ∣ f) (dw' : w ∣ g) :
    ∃ (e : Frame) (a b c : ℝ), Orthonormal ℝ e ∧ rotate e w = Q a b c ∧
      (Simple a b c → ∃ r, (r=plus ∨ r=minus) ∧ (Ratio a b c r ∨ Ratio a c b r ∨ Ratio b c a r)) := by sorry
theorem basis (r : ℝ) (hr : r=plus ∨ r=minus) :
    let a := A₀ r
    let b := B₀ r
    Simple a b 1 ∧ 0 < a ∧ b < 0 ∧
    LinearIndependent ℝ ![U a b,V a b] ∧ lap (U a b)=0 ∧ lap (V a b)=0 ∧
    (U a b).IsHomogeneous 5 ∧ (V a b).IsHomogeneous 5 ∧ Q a b 1 ∣ U a b ∧ Q a b 1 ∣ V a b ∧
    (∀ p : Form, p.IsHomogeneous 5 → lap p = 0 → Q a b 1 ∣ p →
      ∃ s t : ℝ, p = s • U a b + t • V a b) := by sorry
theorem distinct {e : Frame} (he : Orthonormal ℝ e) (t : ℝ) :
    rotate e (Q (A₀ plus) (B₀ plus) 1) ≠ C t * Q (A₀ minus) (B₀ minus) 1 := by sorry
end Five
end Conic
namespace ForgetDB.Harmonics.Signed.Gichev.Spectrum
open Real unitInterval InnerProductSpace
def phase (x : ℝ) : ℂ := Complex.exp (x * Complex.I)
def rayPt (r x : ℝ) : ℂ := r * phase x
def piece (i : ℕ) (c : ℂ) (z : ℂ) : ℝ := (z^i * c).im
def couple (u v : ℂ → ℝ) (z : ℂ) : ℂ := ⟨u z,v z⟩
def ringPt (r : ℝ) (t : I) := rayPt r (((2 : ℕ) : ℝ) * π*t)
def LocalDegree (f : ℂ → ℂ) (D : ℤ) :=
  ∀ᶠ r in 𝓝[>] (0:ℝ), Winds (fun t => f (ringPt r t)) D
def Leading (u : ℂ → ℝ) (k : ℕ) (c : ℂ) : Prop :=
  HarmonicAt u 0 ∧ u 0 = 0 ∧
  ∀ x : ℝ, Tendsto (fun r : ℝ => u (rayPt r x) / r^k) (𝓝[>] 0) (𝓝 (piece k c (phase x)))
def SharedRay (k l : ℕ) (C E : ℂ) :=
  ∃ x, piece k C (phase x) = 0 ∧ piece l E (phase x) = 0
def PairRange (k l : ℕ) (C E : ℂ) (D : ℤ) :=
  ∃ u v, Leading u k C ∧ Leading v l E ∧ LocalDegree (couple u v) D
def rot (k : ℕ) (u : ℝ) (t : ℝ) := cos ((k:ℝ)*t-u)
def sn (k : ℕ) (t : ℝ) := sin ((k:ℝ)*t)
section
local instance w._proof_1 : Nat.AtLeastTwo (1+1) := @Nat.instAtLeastTwoHAddOfNat 1 (@Nat.instNeZeroSucc 0)
def w (F G : ℝ → ℝ) (t : I) := (⟨F (2*π*t),G (2*π*t)⟩ : ℂ)
end
section
local instance Loop._proof_1 : Nat.AtLeastTwo (1+1) := @Nat.instAtLeastTwoHAddOfNat 1 (@Nat.instNeZeroSucc 0)
def Loop (F : ℝ → ℝ) : Prop := Continuous F ∧ F (2*π) = F 0
end
def ray (k j : ℕ) := (j:ℝ)*π/k
def Separate (k l : ℕ) (C : ℂ) := ∀ x, sn k x = 0 → piece l C (phase x) ≠ 0
def Planar (k l : ℕ) (B : ℝ) (D : ℤ) :=
  ∃ u v, Leading u k 1 ∧ Leading v l B ∧ LocalDegree (couple u v) D
def sgn (x : ℝ) : ℝ := if 0 < x then 1 else if x < 0 then -1 else 0
theorem crossing {k : ℕ} {V : ℝ → ℝ} {D : ℤ} (hk : 0 < k) (v : Loop V)
    (hw : Winds (w (sn k) V) D) :
    (D:ℝ) * 2 = - ∑ j ∈ range (2*k), (-1:ℝ)^j * sgn (V (ray k j)) := by sorry
theorem separated_sign {k l : ℕ} {u b : ℝ} {D : ℤ} {C : ℂ} {U V : ℂ → ℝ}
    (hk : k > 0) (hl : l > 0) (sep : Separate k l C)
    (hu : Leading U k 1) (hv : Leading V l C) (h : LocalDegree (couple U V) D)
    (hb : b > 0) (e : ∀ x, piece l C (phase x) = b * rot l u x) :
    let g := k.gcd l
    let a := k/g
    let c := l/g
    (D:ℝ) = if a%2=1 ∧ c%2=1 then -(g:ℝ)*(-1:ℝ)^((a-1)/2)*sgn (cos (a*u)) else 0 := by sorry
section
variable {k l : ℕ} {C E : ℂ} {D : ℤ}
theorem shared_spectrum (hk : k > 0) (hl : l > 0) (hc : C ≠ 0) (he : E ≠ 0)
    (h : SharedRay k l C E) :
    PairRange k l C E D ↔ D = 0 ∨ D.natAbs ∣ k.gcd l := by sorry
theorem separate_restriction (hk : k > 0) (hl : l > 0) (hc : C ≠ 0)
    (h : ¬SharedRay k l C E) (H : PairRange k l C E D) :
    D = 0 ∨ D.natAbs = k.gcd l := by sorry
theorem separate_unique (hk : k > 0) (hl : l > 0) (hc : C ≠ 0)
    (h : ¬SharedRay k l C E) : ∃! D, PairRange k l C E D := by sorry
theorem all_planar_indices (hk : k > 0) (hl : l > 0) :
    (∃ C E, C ≠ 0 ∧ E ≠ 0 ∧ PairRange k l C E D) ↔
      D = 0 ∨ D.natAbs ∣ k.gcd l := by sorry
theorem gcd_six_example :
    let u : ℂ → ℝ := fun z => (z^12).im
    let v : ℂ → ℝ := fun z => (z^18).im + (z^21).im + (z^24).re
    Leading u 12 1 ∧ Leading v 18 1 ∧ LocalDegree (couple u v) (-3) ∧ ¬ Planar 12 18 1 4 := by sorry
end
namespace Prescribe
open MvPolynomial
abbrev Bin := MvPolynomial (Fin 2) ℝ
def pt (z : ℂ) : Fin 2 → ℝ := ![z.re,z.im]
def corrected (l : ℕ) (B : ℝ) (P : Bin) (z : ℂ) :=
  piece l B z + Complex.normSq z ^ l * eval (pt z) P
theorem all_intermediate {k l : ℕ} {B : ℝ} {D : ℤ}
    (hk : k > 0) (hl : l > 0) (hb : B ≠ 0)
    (hd : D.natAbs ≤ k.gcd l) :
    ∃ P : Bin, (∀ x, Tendsto (fun r : ℝ => corrected l B P (rayPt r x) / r^l)
      (𝓝[>] 0) (𝓝 (B*sn l x))) ∧
      LocalDegree (couple (piece k 1) (corrected l B P)) D := by sorry
end Prescribe
namespace EllipticExample
def cubic (z : ℂ) := (z^3).re
def quintic (z : ℂ) := z.re^2*(z^3).im + z.im^2*(z^3).im
section
local instance stretch._proof_1 : Nat.AtLeastTwo (2+1) := @Nat.instAtLeastTwoHAddOfNat 2 (@Nat.instNeZeroSucc 1)
def stretch (z : ℂ) : ℂ := ⟨z.re,√3*z.im⟩
end
def skew (z : ℂ) := (stretch z ^ 5).im
theorem two_indices :
    LocalDegree (couple cubic quintic) 3 ∧ LocalDegree (couple cubic skew) (-3) := by sorry
end EllipticExample
namespace AngularMode
open MvPolynomial
open Angular (base)
def factor (n j : ℕ) (s : ℝ) :=
  (base (n-j) j).eval (cos s) / (base (n-j) j).eval 1
def rad (n j : ℕ) (s : ℝ) := sin s ^ j * factor n j s
def Lead (l : ℕ) (g : Form) (E : ℂ) :=
  ∀ t, Tendsto (fun s => eval (polarPoint s t) g / s^l)
    (𝓝[>] (0:ℝ)) (𝓝 (piece l E (phase t)))
def Degree (f g : Form) (D : ℤ) := ∀ᶠ s in 𝓝[>] (0:ℝ), Winds (polarTrace f g s) D
def Occurs (n k l : ℕ) (C E : ℂ) (D : ℤ) :=
  ∃ f g : Form, Harmonic n f ∧ Harmonic n g ∧ onChart f 0 = 0 ∧ onChart g 0 = 0 ∧
    (∀ s t, eval (polarPoint s t) f = rad n k s * piece k C (phase t)) ∧
    Lead l g E ∧ (Conic.zeroSet f g).Finite ∧ Degree f g D
theorem mode_spectrum {k l : ℕ} {C E : ℂ}
    (hk : k > 0) (hl : l > 0) (hc : C ≠ 0) (he : E ≠ 0) :
    ∀ᶠ n in atTop, ∀ D : ℤ, Occurs n k l C E D ↔ PairRange k l C E D := by sorry
end AngularMode
end ForgetDB.Harmonics.Signed.Gichev.Spectrum
namespace ForgetDB.Harmonics.Signed.Gichev.Spectrum.Surface
open Real
abbrev Plane := ℂ → ℝ
def Smooth (u : Plane) := ∀ᶠ z in 𝓝 (0 : ℂ), ContDiffAt ℝ ∞ u z
def Isolated (f : ℂ → ℂ) : Prop := ∀ᶠ z in 𝓝[≠] (0 : ℂ), f z ≠ 0
def JetOrder (u : Plane) (k : ℕ) : Prop :=
  (∀ i < k, iteratedFDeriv ℝ i u 0 = 0) ∧ iteratedFDeriv ℝ k u 0 ≠ 0
def taylorTerm (u : Plane) (k : ℕ) (z : ℂ) : ℝ :=
  iteratedFDeriv ℝ k u 0 (fun _ => z) / (k.factorial : ℝ)
structure Symbol where
  xx : ℝ
  xy : ℝ
  yy : ℝ
def Symbol.Positive (a : Symbol) : Prop := 0 < a.xx ∧ 0 < a.xx*a.yy - a.xy^2
def Symbol.scale (a : Symbol) (r : ℝ) : Symbol := ⟨r*a.xx,r*a.xy,r*a.yy⟩
def first (u : Plane) (z x : ℂ) : ℝ := fderiv ℝ u z x
def second (u : Plane) (z x y : ℂ) : ℝ := fderiv ℝ (fderiv ℝ u) z x y
def Symbol.apply (a : Symbol) (u : Plane) (z : ℂ) : ℝ :=
  a.xx * second u z 1 1 + a.xy * (second u z 1 Complex.I + second u z Complex.I 1) +
    a.yy * second u z Complex.I Complex.I
structure Operator where
  xx : Plane
  xy : Plane
  yy : Plane
  dx : Plane
  dy : Plane
  pot : Plane
def Operator.symbol (L : Operator) (z : ℂ) : Symbol := ⟨L.xx z,L.xy z,L.yy z⟩
structure Operator.Regular (L : Operator) : Prop where
  xx : ContinuousAt L.xx 0
  xy : ContinuousAt L.xy 0
  yy : ContinuousAt L.yy 0
  dx : ContinuousAt L.dx 0
  dy : ContinuousAt L.dy 0
  pot : ContinuousAt L.pot 0
def Operator.apply (L : Operator) (u : Plane) (z : ℂ) : ℝ :=
  (L.symbol z).apply u z + (L.dx z * first u z 1 + L.dy z * first u z Complex.I) +
    L.pot z * u z
def Operator.Solves (L : Operator) (u : Plane) : Prop :=
  ∀ᶠ z in 𝓝 (0:ℂ), L.apply u z = 0
def Operator.Common (L K : Operator) : Prop :=
  ∃ M : Symbol, M.Positive ∧ ∃ α β : ℝ, α ≠ 0 ∧ β ≠ 0 ∧
    L.symbol 0 = M.scale α ∧ K.symbol 0 = M.scale β
theorem elliptic_jet_index {u v : Plane} {k l : ℕ} {L K : Operator}
    (hk : 0 < k) (hl : 0 < l) (su : Smooth u) (sv : Smooth v)
    (hu : JetOrder u k) (hv : JetOrder v l)
    (a : L.Regular) (b : K.Regular) (common : L.Common K)
    (sol : L.Solves u) (sol' : K.Solves v)
    (iso : Isolated (couple u v)) :
    u 0 = 0 ∧ v 0 = 0 ∧ ∃! D : ℤ,
      LocalDegree (couple u v) D ∧ D.natAbs ≤ Nat.gcd k l := by sorry
structure MetricData where
  E : Plane
  F : Plane
  G : Plane
namespace Coordinates
def X (T : ℂ → ℂ) : Plane := Complex.reCLM ∘ T
def Y (T : ℂ → ℂ) : Plane := Complex.imCLM ∘ T
def a (T : ℂ → ℂ) (z : ℂ) := first (X T) z 1
def b (T : ℂ → ℂ) (z : ℂ) := first (X T) z Complex.I
def c (T : ℂ → ℂ) (z : ℂ) := first (Y T) z 1
def d (T : ℂ → ℂ) (z : ℂ) := first (Y T) z Complex.I
end Coordinates
namespace MetricData
open Coordinates
def det (g : MetricData) (z : ℂ) := g.E z * g.G z - g.F z ^ 2
def vol (g : MetricData) (z : ℂ) := √(g.det z)
def A (g : MetricData) (z : ℂ) := g.G z / g.vol z
def B (g : MetricData) (z : ℂ) := -g.F z / g.vol z
def C (g : MetricData) (z : ℂ) := g.E z / g.vol z
def row (a b u : Plane) (z : ℂ) := a z * first u z 1 + b z * first u z Complex.I
def divergence (g : MetricData) (u : Plane) (z : ℂ) :=
  first (row g.A g.B u) z 1 + first (row g.B g.C u) z Complex.I
def laplace (g : MetricData) (u : Plane) (z : ℂ) := g.divergence u z / g.vol z
structure Regular (g : MetricData) : Prop where
  e : ContDiffAt ℝ 1 g.E 0
  f : ContDiffAt ℝ 1 g.F 0
  g' : ContDiffAt ℝ 1 g.G 0
  pos : 0 < g.E 0
  det : 0 < g.det 0
def Eigen (g : MetricData) (u : Plane) (μ : ℝ) : Prop :=
  ∀ᶠ z in 𝓝 (0:ℂ), g.laplace u z + μ * u z = 0
section
local instance Harmonic._proof_1 : Nat.AtLeastTwo (1+1) := @Nat.instAtLeastTwoHAddOfNat 1 (@Nat.instNeZeroSucc 0)
def Harmonic (g : MetricData) (u : Plane) : Prop :=
  ContDiffAt ℝ 2 u 0 ∧ g.laplace u =ᶠ[𝓝 0] 0
end
def Isothermal (g : MetricData) : Prop :=
  ∀ᶠ z in 𝓝 (0:ℂ), 0 < g.E z ∧ g.F z = 0 ∧ g.G z = g.E z
structure PullbackAt (g h : MetricData) (T : ℂ → ℂ) (z : ℂ) : Prop where
  e : h.E z = g.E (T z) * (a T z)^2 + 2*g.F (T z)*a T z*c T z + g.G (T z)*(c T z)^2
  f : h.F z = g.E (T z) * a T z*b T z + g.F (T z)*(a T z*d T z + b T z*c T z) +
              g.G (T z) * c T z*d T z
  g' : h.G z = g.E (T z) * (b T z)^2 + 2*g.F (T z)*b T z*d T z + g.G (T z)*(d T z)^2
def Pullback (g h : MetricData) (T : ℂ → ℂ) : Prop :=
  ∀ᶠ z in 𝓝 (0:ℂ), g.PullbackAt h T z
end MetricData
def SmoothMap (g : ℂ → ℂ) : Prop := ∀ᶠ z in 𝓝 (0:ℂ), ContDiffAt ℝ ∞ g z
def jac (g : ℂ → ℂ) := cross (fderiv ℝ g 0 1) (fderiv ℝ g 0 Complex.I)
structure Chart {S : Type*} [TopologicalSpace S] (o : S) where
  param : OpenPartialHomeomorph ℂ S
  origin : 0 ∈ param.source
  centre : param 0 = o
  metric : MetricData
def Punctured {S : Type*} [TopologicalSpace S] (o : S) (u v : S → ℝ) : Prop :=
  ∀ᶠ x in 𝓝[≠] o, u x ≠ 0 ∨ v x ≠ 0
namespace Chart
variable {S : Type*} [TopologicalSpace S] {o : S} {k l : ℕ} {u v : S → ℝ}
def pull (a : Chart o) (u : S → ℝ) : Plane := u ∘ a.param
def Order (a : Chart o) (u : S → ℝ) (k : ℕ) := JetOrder (a.pull u) k
def Taylor (a : Chart o) (u : S → ℝ) (k : ℕ) := taylorTerm (a.pull u) k
def Index (a : Chart o) (u v : S → ℝ) (D : ℤ) := LocalDegree (couple (a.pull u) (a.pull v)) D
def Harmonic (a : Chart o) (u : S → ℝ) := a.metric.Harmonic (a.pull u)
def Eigen (a : Chart o) (u : S → ℝ) (μ : ℝ) := a.metric.Eigen (a.pull u) μ
theorem eigen_index {μ ν : ℝ} {a : Chart o}
    (r : a.metric.Regular) (hk : 0 < k) (hl : 0 < l)
    (su : Smooth (a.pull u)) (sv : Smooth (a.pull v)) (hu : a.Order u k) (hv : a.Order v l)
    (eu : a.Eigen u μ) (ev : a.Eigen v ν) (iso : Punctured o u v) :
    u o = 0 ∧ v o = 0 ∧ ∃! D : ℤ, a.Index u v D ∧ D.natAbs ≤ Nat.gcd k l := by sorry
def transition (a b : Chart o) := a.param.symm ∘ b.param
structure Compatible (a b : Chart o) : Prop where
  forward : SmoothMap (a.transition b)
  backward : SmoothMap (b.transition a)
def PolynomialGerm (a : Chart o) (u : S → ℝ) : Prop :=
  ∃ P : Polynomial ℂ, a.pull u =ᶠ[𝓝 0] fun z => (P.eval z).im
structure IsothermalFor (a b : Chart o) : Prop where
  regular : a.metric.Regular
  compatible : a.Compatible b
  oriented : 0 < jac (a.transition b)
  tensor : a.metric.Pullback b.metric (a.transition b)
  conformal : b.metric.Isothermal
def Initial (a b : Chart o) (u : S → ℝ) (k : ℕ) (c : ℂ) : Prop :=
  a.Harmonic u ∧ a.Order u k ∧ b.Taylor u k = piece k c
def RangeAt (a b : Chart o) (k l : ℕ) (c e : ℂ) (D : ℤ) : Prop :=
  ∃ u v : S → ℝ, a.Initial b u k c ∧ a.Initial b v l e ∧
    u o = 0 ∧ v o = 0 ∧ Punctured o u v ∧ a.Index u v D
variable {D : ℤ} {a b : Chart o} {c e : ℂ}
theorem surface_shared (h : a.IsothermalFor b) (hk : 0 < k) (hl : 0 < l)
    (n : c ≠ 0) (m : e ≠ 0) (ray : SharedRay k l c e) :
    a.RangeAt b k l c e D ↔ D = 0 ∨ D.natAbs ∣ k.gcd l := by sorry
theorem surface_separated (h : a.IsothermalFor b) (hk : 0 < k) (hl : 0 < l)
    (n : c ≠ 0) (m : e ≠ 0) (ray : ¬SharedRay k l c e) :
    (∃! D, a.RangeAt b k l c e D) ∧
    ∀ D, a.RangeAt b k l c e D → D = 0 ∨ D.natAbs = k.gcd l := by sorry
theorem surface_polynomials (h : a.IsothermalFor b) (hk : 0 < k) (hl : 0 < l)
    (n : c ≠ 0) (m : e ≠ 0) (d : a.RangeAt b k l c e D) :
    ∃ u v : S → ℝ, b.PolynomialGerm u ∧ b.PolynomialGerm v ∧
      a.Initial b u k c ∧ a.Initial b v l e ∧
      u o = 0 ∧ v o = 0 ∧ Punctured o u v ∧ a.Index u v D := by sorry
end Chart
end ForgetDB.Harmonics.Signed.Gichev.Spectrum.Surface
