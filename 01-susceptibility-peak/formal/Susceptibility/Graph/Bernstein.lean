module

public import Susceptibility.Graph.Certificate
public import Susceptibility.Graph.Comparison

/-!
A finite Bernstein witness for each wide interval and scalar evaluations
for the short one. The approximation by a single polynomial is separate.
-/

@[expose] public section
noncomputable section
open Set Polynomial
namespace Susceptibility.Graph

/-- After mapping [0,1] onto [a,b], the coefficients here include the
binomial factor and have the target lower bound subtracted. -/
def BernsteinLower (p : Polynomial ℝ) (d : ℕ) (a b m : ℝ) : Prop :=
  ∃ c : Fin (d+1) → ℚ, (∀ i, 0 ≤ c i) ∧
    p.comp (C a + C (b-a)*X) - C m =
      ∑ i : Fin (d+1), C (c i : ℝ) * X^i.val * (1-X)^(d-i.val)

theorem BernsteinLower.bound {p : Polynomial ℝ} {a b m : ℝ} {d : ℕ}
    (h : BernsteinLower p d a b m) (hab : a < b) (x : ℝ) (hx : x ∈ Icc a b) :
    m ≤ value p x := by
  obtain ⟨c, hc, heq⟩ := h
  let t := (x-a)/(b-a)
  have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr hx.1) (sub_pos.mpr hab).le
  have ht' : 0 ≤ 1 - t := sub_nonneg.mpr
    ((div_le_iff₀ (sub_pos.mpr hab)).mpr (by linarith [hx.2]))
  have he : a + (b-a)*t = x := by
    unfold t
    rw [mul_div_cancel₀ _ (sub_pos.mpr hab).ne']
    ring
  have H := congrArg (eval t) heq
  simp only [eval_sub, eval_comp, eval_add, eval_mul, eval_C, eval_X, he,
    eval_finsetSum, eval_pow, eval_one] at H
  apply sub_nonneg.mp
  unfold value
  rw [H]
  exact Finset.sum_nonneg fun i _ =>
    mul_nonneg (mul_nonneg (show 0 ≤ (c i : ℝ) by exact_mod_cast hc i) (pow_nonneg ht _)) (pow_nonneg ht' _)

def polyNumerator (p : Polynomial ℝ) :=
  p * p.derivative.derivative - p.derivative^2

theorem polyNumerator_eq (p : Polynomial ℝ) :
    numerator (value p) = value (polyNumerator p) := by
  unfold numerator polyNumerator
  rw [poly_deriv, poly_deriv]
  ext x
  simp only [value, eval_sub, eval_mul, eval_pow]

def margin := size * (tightU - tightL)

theorem short_error (f : ℝ → ℝ) (hd : Differentiable ℝ f)
    (hb : ∀ x ∈ Icc (-3 : ℝ) 3, |deriv f x| ≤ size)
    {x : ℝ} (hx : x ∈ Icc tightL tightU) : |f x - f tightL| ≤ margin := by
  obtain ⟨c, hc, heq⟩ := divided_difference f tightL x hd.differentiableOn
  rw [uIcc_of_le hx.1] at hc
  have hc' : c ∈ Icc (-3 : ℝ) 3 :=
    ⟨le_trans (by norm_num [tightL]) hc.1, le_trans (hc.2.trans hx.2) (by norm_num [tightU])⟩
  rw [heq, abs_mul, abs_of_nonneg (sub_nonneg.mpr hx.1), mul_comm]
  exact mul_le_mul (hb c hc') (show x - tightL ≤ tightU - tightL by linarith [hx.2]) (sub_nonneg.mpr hx.1)
    (by unfold size; positivity)

structure FiniteTests (p : Polynomial ℝ) : Prop where
  left : BernsteinLower (polyNumerator p) 766 (-3) 1 (98266/10^8)
  slope : BernsteinLower (-(polyNumerator p).derivative) 765 (7/8) (9/8) (57636625/10^8)
  right : BernsteinLower (-(polyNumerator p)) 766 (9/8) 3 (17212082/10^8)
  low : budget < value (polyNumerator p) tightL
  high : value (polyNumerator p) tightU < -budget
  at_three : 11 + eta < value p 3
  height : 3/2 + margin ≤ value p tightL
  rise : value p.derivative tightL ∈ Icc (1+margin) (2-margin)

/-- The interval and scalar conclusions shared by both methods of
verifying polynomial signs. -/
structure PolynomialBounds (p : Polynomial ℝ) : Prop where
  left : ∀ x ∈ Icc (-3 : ℝ) 1, 98266/10^8 ≤ (polyNumerator p).eval x
  slope : ∀ x ∈ Icc (7/8 : ℝ) (9/8), 57636625/10^8 ≤ -(polyNumerator p).derivative.eval x
  right : ∀ x ∈ Icc (9/8 : ℝ) 3, 17212082/10^8 ≤ -(polyNumerator p).eval x
  low : budget < value (polyNumerator p) tightL
  high : value (polyNumerator p) tightU < -budget
  at_three : 11 + eta < value p 3
  height : 3/2 + margin ≤ value p tightL
  rise : value p.derivative tightL ∈ Icc (1+margin) (2-margin)

def Approximation (p : Polynomial ℝ) := ∀ x ∈ Icc (-3 : ℝ) 3,
    Near (phi x) (value p x) ∧ Near (deriv phi x) (value p.derivative x) ∧
    Near (deriv (deriv phi) x) (value p.derivative.derivative x) ∧
    Near (deriv (deriv (deriv phi)) x) (value p.derivative.derivative.derivative x)

theorem FiniteTests.bounds {p : Polynomial ℝ} (t : FiniteTests p) : PolynomialBounds p := by
  refine ⟨t.left.bound (by norm_num), ?_, ?_, t.low, t.high, t.at_three, t.height, t.rise⟩
  · intro x hx
    simpa only [value, eval_neg] using t.slope.bound (by norm_num) x hx
  · intro x hx
    simpa only [value, eval_neg] using t.right.bound (by norm_num) x hx

theorem PolynomialBounds.compact {p : Polynomial ℝ} (t : PolynomialBounds p) (h : Approximation p) :
    CompactTests (value p) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, t.at_three, ?_, ?_⟩
  · simp only [poly_deriv]
    exact h
  · rw [polyNumerator_eq]
    exact t.left
  · rw [polyNumerator_eq, poly_deriv]
    exact t.slope
  · rw [polyNumerator_eq]
    exact t.right
  · rw [polyNumerator_eq]
    exact t.low
  · rw [polyNumerator_eq]
    exact t.high
  · intro x hx
    have H := short_error (value p) (poly_smooth p).first (by
      rw [poly_deriv]
      exact fun _ hy => (h _ hy).2.1.1) hx
    linarith [(abs_le.mp H).1, t.height]
  · intro x hx
    rw [poly_deriv]
    have H := short_error (value p.derivative) (poly_smooth p.derivative).first (by
      rw [poly_deriv]
      exact fun _ hy => (h _ hy).2.2.1.1) hx
    constructor <;> linarith [(abs_le.mp H).1, (abs_le.mp H).2, t.rise.1, t.rise.2]

theorem FiniteTests.compact {p : Polynomial ℝ} (t : FiniteTests p) (h : Approximation p) :
    CompactTests (value p) := t.bounds.compact h

end Susceptibility.Graph
