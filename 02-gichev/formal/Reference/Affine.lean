module
public import Reference.Angular

-- Comparator reference only. Affine orders, winding and finite sections of a pair of forms.
@[expose] public section
noncomputable section
open Finset Filter Topology
open scoped ContDiff
namespace ForgetDB.Harmonics.Signed
open MvPolynomial Real unitInterval MeasureTheory
abbrev Point := ℝ × ℝ
abbrev Form := MvPolynomial (Fin 3) ℝ
abbrev Space := EuclideanSpace ℝ (Fin 3)
abbrev Sphere := Metric.sphere (0 : Space) 1
def Harmonic (n : ℕ) (f : Form) : Prop :=
  f.IsHomogeneous n ∧ ∑ i, pderiv i (pderiv i f) = 0
def area : Measure Sphere := (volume : Measure Space).toSphere
def value (f : Form) (z : Sphere) : ℝ := eval (EuclideanSpace.equiv (Fin 3) ℝ z.val) f
def average (f : Form) : ℝ := (area.real Set.univ)⁻¹ * ∫ z, value f z ∂area
def affine (p : Point) : Fin 3 → ℝ := ![p.1, p.2, 1]
def onChart (f : Form) (p : Point) : ℝ := eval (affine p) f
def translated (p : Point) (f : Form) : MvPolynomial (Fin 2) ℝ :=
  aeval ![X 0 + C p.1, X 1 + C p.2, 1] f
def orderAt (p : Point) (f : Form) : ℕ :=
  sInf {j : ℕ | ∃ d ∈ (translated p f).support, d.degree = j}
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
def jacobian (f g : Form) (p : Point) : ℝ :=
  onChart (pderiv 0 f) p * onChart (pderiv 1 g) p -
  onChart (pderiv 1 f) p * onChart (pderiv 0 g) p
def around (p : Point) (r : ℝ) (t : I) : Point :=
  (p.1 + r * cos (2 * π * t), p.2 + r * sin (2 * π * t))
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

end ForgetDB.Harmonics.Signed
