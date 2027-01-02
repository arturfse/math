module
public import Reference.Spectrum

-- Comparator reference only. Elliptic equations, metrics and surface germs in local charts.
@[expose] public section
noncomputable section
open Finset Filter Topology
open scoped ContDiff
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

-- Paper 2.1, row 18 of the statement index.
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
def Harmonic (g : MetricData) (u : Plane) : Prop :=
  ContDiffAt ℝ 2 u 0 ∧ g.laplace u =ᶠ[𝓝 0] 0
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

-- Paper 2.1, row 18 of the statement index.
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

-- Paper 2.6, row 19 of the statement index.
theorem surface_shared (h : a.IsothermalFor b) (hk : 0 < k) (hl : 0 < l)
    (n : c ≠ 0) (m : e ≠ 0) (ray : SharedRay k l c e) :
    a.RangeAt b k l c e D ↔ D = 0 ∨ D.natAbs ∣ k.gcd l := by sorry

-- Paper 2.6, row 19 of the statement index.
theorem surface_separated (h : a.IsothermalFor b) (hk : 0 < k) (hl : 0 < l)
    (n : c ≠ 0) (m : e ≠ 0) (ray : ¬SharedRay k l c e) :
    (∃! D, a.RangeAt b k l c e D) ∧
    ∀ D, a.RangeAt b k l c e D → D = 0 ∨ D.natAbs = k.gcd l := by sorry

-- Paper 2.6, row 19 of the statement index.
theorem surface_polynomials (h : a.IsothermalFor b) (hk : 0 < k) (hl : 0 < l)
    (n : c ≠ 0) (m : e ≠ 0) (d : a.RangeAt b k l c e D) :
    ∃ u v : S → ℝ, b.PolynomialGerm u ∧ b.PolynomialGerm v ∧
      a.Initial b u k c ∧ a.Initial b v l e ∧
      u o = 0 ∧ v o = 0 ∧ Punctured o u v ∧ a.Index u v D := by sorry

end Chart
end ForgetDB.Harmonics.Signed.Gichev.Spectrum.Surface
