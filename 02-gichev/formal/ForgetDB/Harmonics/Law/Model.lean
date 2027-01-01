module

public import ForgetDB.Harmonics.Signed.Forms
public import Mathlib.Probability.Distributions.Beta
public import Mathlib.Probability.Distributions.Gamma
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni

/-! # The finite-degree experiment and the pooled law -/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory Filter Topology
open ForgetDB.Harmonics.Signed

noncomputable section
namespace ForgetDB.Harmonics.Law

def rate (n : ℕ) : ℝ := n * ((n : ℝ) + 1) / 2

abbrev Modes (n : ℕ) := Fin (2 * n + 1)
abbrev Sample (n : ℕ) := (Bool × Modes n) → ℝ

/-- Two independent rows of standard normal coefficients. -/
def gaussian (n : ℕ) : Measure (Sample n) := Measure.pi fun _ => gaussianReal 0 1

instance (n : ℕ) : IsProbabilityMeasure (gaussian n) := by unfold gaussian; infer_instance

variable {n : ℕ}

def expansion (b : Modes n → Form) (x : Sample n) (i : Bool) : Form :=
  ∑ j, (x (i, j)) • b j

/-- An orthonormal basis for the degree n harmonic forms. -/
structure Basis (n : ℕ) where
  mode : Modes n → Form
  harmonic : ∀ i, Harmonic n (mode i)
  ortho : ∀ i j, average (mode i * mode j) = if i = j then 1 else 0
  spans : ∀ f, Harmonic n f → ∃ x : Modes n → ℝ, f = ∑ j, x j • mode j

/-- Choose one unit representative per line by the first nonzero coordinate. -/
def positiveLift (z : Sphere) : Prop :=
  ∃ i : Fin 3, 0 < z.val i ∧ ∀ j < i, z.val j = 0

def projectiveZeros (f g : Form) : Set Sphere :=
  {z | positiveLift z ∧ value f z = 0 ∧ value g z = 0}

/-- The third basis vector is the pole and the first two are tangent. -/
structure Frames where
  axis : Sphere → Fin 3 → Space
  ortho : ∀ z, Orthonormal ℝ (axis z)
  north : ∀ z, axis z 2 = z.val

def inFrame (T : Frames) (z : Sphere) (f : Form) : Form :=
  MvPolynomial.aeval (fun i => ∑ j,
    MvPolynomial.C (T.axis z j i) * MvPolynomial.X j) f

def determinantMoment (n : ℕ) (f g : Form) : ℝ := by
  classical
  exact if h : Nonempty (Rows n f g 0) then average (Classical.choice h).det else 0

/-- On a simple real zero this is the determinant moment divided by the
Jacobian in the selected orthonormal frame. -/
def weight (n : ℕ) (T : Frames) (f g : Form) (z : Sphere) : ℝ :=
  let u := inFrame T z f
  let v := inFrame T z g
  determinantMoment n u v / jacobian u v 0

/-- Finite marked sample, with distinct points and possibly repeated marks. -/
structure Observation where
  points : Finset Sphere
  w : Sphere → ℝ

/-- Infinite intersections are assigned the empty set on the exceptional
event. Simple finite intersection is a separate geometric requirement. -/
def observe (T : Frames) (b : Basis n) (x : Sample n) : Observation := by
  classical
  let f := expansion b.mode x false
  let g := expansion b.mode x true
  let Z := projectiveZeros f g
  exact ⟨if h : Z.Finite then h.toFinset else ∅, weight n T f g⟩

def Observation.size (o : Observation) : ℝ := o.points.card

def Observation.neg (o : Observation) : ℝ :=
  (o.points.filter fun z => o.w z < 0).card

def Observation.total (o : Observation) (n : ℕ) (h : ℝ → ℝ) : ℝ :=
  ∑ z ∈ o.points, h (rate n * o.w z)

def expectedSize (T : Frames) (b : Basis n) : ℝ :=
  ∫ x, (observe T b x).size ∂gaussian n

def pooled (T : Frames) (b : Basis n) (h : ℝ → ℝ) : ℝ :=
  (∫ x, (observe T b x).total n h ∂gaussian n) / expectedSize T b

def negativeFraction (T : Frames) (b : Basis n) : ℝ :=
  (∫ x, (observe T b x).neg ∂gaussian n) / expectedSize T b

def ratio (z : (ℝ × ℝ) × ℝ) : ℝ := 1 + Real.log (z.1.1 / z.1.2) / z.2

/-- Product measure imposes independence. The second gamma parameter is rate. -/
def threeLaw (μ : Measure ℝ) : Measure ℝ :=
  ((μ.prod μ).prod (gammaMeasure 2 1)).map ratio

def finiteLaw (n : ℕ) : Measure ℝ :=
  if n ≤ 1 then Measure.dirac 1 else threeLaw (betaMeasure 2 (n - 1 : ℝ))

def limitLaw : Measure ℝ := threeLaw (gammaMeasure 2 1)

def boundedTest (h : ℝ → ℝ) : Prop := Measurable h ∧ ∃ K : ℝ, ∀ t, |h t| ≤ K

def formula (n : ℕ) : ℝ :=
  (3 * (n : ℝ) - 1) / (2 * ((n : ℝ) + 1)) -
    (2 * (n : ℝ) / ((n : ℝ) + 1)) * ((harmonic (2 * n) : ℝ) - harmonic n)

def limitNegative : ℝ := 3 / 2 - 2 * Real.log 2

/-- Target of the finite-degree part of Theorem 8, including existence
of the expectations and the simultaneous almost-sure statement. -/
def FiniteClaim (T : Frames) (b : Basis n) : Prop :=
  Integrable (fun x => (observe T b x).size) (gaussian n) ∧
  expectedSize T b = rate n ∧
  (∀ h, boundedTest h →
    Integrable (fun x => (observe T b x).total n h) (gaussian n) ∧
    pooled T b h = ∫ y, h y ∂finiteLaw n) ∧
  negativeFraction T b = formula n ∧
  ∀ᵐ x ∂gaussian n, ∀ z ∈ projectiveZeros
    (expansion b.mode x false) (expansion b.mode x true),
    (observe T b x).w z ≠ 0

def Theorem8 (T : Frames) (b : ∀ n : ℕ, Basis n) : Prop :=
  (∀ n, 1 ≤ n → FiniteClaim T (b n)) ∧
  Tendsto (fun n => negativeFraction T (b n)) atTop (𝓝 limitNegative)

end ForgetDB.Harmonics.Law
