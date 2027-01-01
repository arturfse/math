module

public import Susceptibility.Graph.Excursion
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-!
Error propagation in the compact certificate of §5. No Python output
enters Lean as a constant or as an axiom. The numerical estimates appear
as explicit hypotheses about a degree-at-most-384 candidate polynomial.
-/

@[expose] public section
noncomputable section
open Set
namespace Susceptibility.Graph

def budget : ℝ := 1 / 2^110
def eta : ℝ := 1 / 2^139
def size : ℝ := 2^20

def Near (x y : ℝ) : Prop := |y| ≤ size ∧ |x - y| ≤ eta

theorem product_error {x y a b : ℝ} (hx : Near x a) (hy : Near y b) :
    |x*y - a*b| ≤ 2*size*eta + eta^2 := by
  have he : 0 ≤ eta := by unfold eta; positivity
  have ha := mul_le_mul hx.1 hy.2 (abs_nonneg _) ((abs_nonneg _).trans hx.1)
  have hb := mul_le_mul hy.1 hx.2 (abs_nonneg _) ((abs_nonneg _).trans hy.1)
  have hc := mul_le_mul hx.2 hy.2 (abs_nonneg _) he
  rw [show x*y - a*b = (a*(y-b) + b*(x-a)) + (x-a)*(y-b) by ring]
  refine (abs_add_le _ _).trans ((add_le_add_left (abs_add_le _ _) _).trans ?_)
  rw [abs_mul, abs_mul, abs_mul]
  linarith

theorem error_budget {x y u v a b c d : ℝ}
    (hx : Near x a) (hy : Near y b) (hu : Near u c) (hv : Near v d) :
    |(x*y - u*v) - (a*b - c*d)| < budget := by
  rw [show x*y - u*v - (a*b - c*d) = (x*y-a*b) - (u*v-c*d) by ring]
  refine (abs_sub _ _).trans_lt ((add_le_add (product_error hx hy)
    (product_error hu hv)).trans_lt ?_)
  norm_num [eta, size, budget]

structure ThreeDerivatives (f : ℝ → ℝ) : Prop where
  first : Differentiable ℝ f
  second : Differentiable ℝ (deriv f)
  third : Differentiable ℝ (deriv (deriv f))

theorem numerator_slope {f : ℝ → ℝ} (h : ThreeDerivatives f) (x : ℝ) :
    deriv (numerator f) x = f x * deriv (deriv (deriv f)) x -
      deriv f x * deriv (deriv f) x := by
  have hp := (h.first x).hasDerivAt.fun_mul (h.third x).hasDerivAt
  have hq := (h.second x).hasDerivAt.fun_mul (h.second x).hasDerivAt
  unfold numerator
  simp only [sq]
  rw [(hp.fun_sub hq).deriv]
  ring

def polynomial (a : Fin 385 → ℤ) : Polynomial ℝ :=
  ∑ i : Fin 385, Polynomial.C ((a i : ℝ) / 2^1320) * Polynomial.X ^ i.val

def value (p : Polynomial ℝ) (x : ℝ) := p.eval x

theorem poly_deriv (p : Polynomial ℝ) :
    deriv (value p) = value p.derivative := funext fun _ => p.deriv

theorem poly_smooth (p : Polynomial ℝ) : ThreeDerivatives (value p) := by
  refine ⟨p.differentiable, ?_, ?_⟩
  · rw [poly_deriv]
    exact p.derivative.differentiable
  · rw [poly_deriv, poly_deriv]
    exact p.derivative.derivative.differentiable

def tightL : ℝ := 1008817680289224291912063856 / 10^27
def tightU : ℝ := 1008817680289224291912063857 / 10^27

/-- Mathematical content needed from the approximation and finite tests.
The last two bounds are coarse requirements on the short root interval. -/
structure CompactTests (p : ℝ → ℝ) : Prop where
  approx : ∀ x ∈ Icc (-3 : ℝ) 3, Near (phi x) (p x) ∧
    Near (deriv phi x) (deriv p x) ∧ Near (deriv (deriv phi) x) (deriv (deriv p) x) ∧
    Near (deriv (deriv (deriv phi)) x) (deriv (deriv (deriv p)) x)
  left : ∀ x ∈ Icc (-3 : ℝ) 1, 98266 / 10^8 ≤ numerator p x
  slope : ∀ x ∈ Icc (7/8 : ℝ) (9/8), 57636625 / 10^8 ≤ -deriv (numerator p) x
  right : ∀ x ∈ Icc (9/8 : ℝ) 3, 17212082 / 10^8 ≤ -numerator p x
  low : budget < numerator p tightL
  high : numerator p tightU < -budget
  at_three : 11 + eta < p 3
  height : ∀ x ∈ Icc tightL tightU, 3/2 ≤ p x
  rise : ∀ x ∈ Icc tightL tightU, deriv p x ∈ Icc (1 : ℝ) 2

theorem CompactTests.atThree {p : ℝ → ℝ} (t : CompactTests p) : 24 < profile 3 := by
  have H := abs_le.mp (t.approx 3 (by norm_num)).1.2
  have hphi : 11 < phi 3 := by linarith [t.at_three]
  unfold phi at hphi
  have hp : 0 < profile 3 := pos_of_mul_pos_right
    (lt_trans (by norm_num : (0 : ℝ) < 11) hphi) (by positivity)
  have hc : Real.sqrt (2 * Real.pi) / 8 < 3 / 8 := by
    have := Real.sq_sqrt (show 0 ≤ 2 * Real.pi by positivity)
    nlinarith [Real.pi_lt_four]
  linarith [mul_lt_mul_of_pos_right hc hp]

theorem CompactTests.error {p : ℝ → ℝ} (t : CompactTests p)
    (x : ℝ) (hx : x ∈ Icc (-3 : ℝ) 3) : |numerator phi x - numerator p x| < budget := by
  obtain ⟨h0, h1, h2, _⟩ := t.approx x hx
  simpa only [numerator, sq] using error_budget h0 h2 h1 h1

theorem CompactTests.slope_error {p : ℝ → ℝ} (t : CompactTests p)
    (hf : ThreeDerivatives phi) (hp : ThreeDerivatives p)
    (x : ℝ) (hx : x ∈ Icc (-3 : ℝ) 3) :
    |deriv (numerator phi) x - deriv (numerator p) x| < budget := by
  obtain ⟨h0, h1, h2, h3⟩ := t.approx x hx
  rw [numerator_slope hf, numerator_slope hp]
  exact error_budget h0 h3 h1 h2

theorem CompactTests.range {p : ℝ → ℝ} (t : CompactTests p) (x : ℝ)
    (hx : x ∈ Icc tightL tightU) : 0 < growth phi x ∧ growth phi x < profile x := by
  have hx' : x ∈ Icc (-3 : ℝ) 3 :=
    ⟨le_trans (by norm_num [tightL]) hx.1, le_trans hx.2 (by norm_num [tightU])⟩
  have hv := abs_le.mp (t.approx x hx').1.2
  have hd := abs_le.mp (t.approx x hx').2.1.2
  have he : eta < 1 / 8 := by norm_num [eta]
  have hphi : 4/3 < phi x := by linarith [t.height x hx]
  have hder : 0 < deriv phi x ∧ deriv phi x < 9/4 := by
    constructor <;> linarith [(t.rise x hx).1, (t.rise x hx).2]
  have hphi0 : 0 < phi x := by linarith
  have hg : growth phi x < 2 := (div_lt_iff₀ hphi0).mpr (by linarith)
  have hc : Real.sqrt (2 * Real.pi) / 8 < 1 / 2 := by
    have := Real.sq_sqrt (show 0 ≤ 2 * Real.pi by positivity)
    nlinarith [Real.pi_lt_four]
  have hprof : 0 < profile x := by
    unfold phi at hphi0
    exact pos_of_mul_pos_right hphi0 (by positivity)
  have h2 := mul_lt_mul_of_pos_right hc hprof
  unfold phi at hphi
  exact ⟨div_pos hder.1 hphi0, hg.trans (by linarith)⟩

theorem CompactTests.signs {p : ℝ → ℝ} (t : CompactTests p) (hf : ThreeDerivatives phi)
    (hp : ThreeDerivatives p) :
    (∀ x ∈ Icc (-3 : ℝ) 1, 0 < numerator phi x) ∧
    (∀ x ∈ Icc (7/8 : ℝ) (9/8), deriv (numerator phi) x < 0) ∧
    (∀ x ∈ Icc (9/8 : ℝ) 3, numerator phi x < 0) ∧
    0 < numerator phi tightL ∧ numerator phi tightU < 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    have he := abs_lt.mp (t.error x ⟨hx.1, hx.2.trans (by norm_num)⟩)
    linarith [t.left x hx, show budget < 98266 / 10^8 by norm_num [budget]]
  · intro x hx
    have he := abs_lt.mp (t.slope_error hf hp x
      ⟨le_trans (by norm_num) hx.1, hx.2.trans (by norm_num)⟩)
    linarith [t.slope x hx, show budget < 57636625 / 10^8 by norm_num [budget]]
  · intro x hx
    have he := abs_lt.mp (t.error x ⟨le_trans (by norm_num) hx.1, hx.2⟩)
    linarith [t.right x hx, show budget < 17212082 / 10^8 by norm_num [budget]]
  · have := abs_lt.mp (t.error tightL (by norm_num [tightL]))
    linarith [t.low]
  · have := abs_lt.mp (t.error tightU (by norm_num [tightU]))
    linarith [t.high]

end Susceptibility.Graph
