module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Tactic.NormNum

/-!
# Where the logarithmic derivative of susceptibility reaches its maximum

Janson and Warnke ask about the maximum of the relative growth rate of
susceptibility in the critical random graph. Here the starting point is
the integral for the limiting profile in (2.2) of the accompanying paper.
The coefficients follow (3.1) and (3.2). The identification of the integral
with the random graph limit belongs to the probability literature.

Comparator checks the statement below against the proof in
`Susceptibility.Graph.Article`. This module imports only Mathlib.
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
namespace Susceptibility.Graph

/-- One step of the Takács recurrence (3.1), with the sum over indices 1 through n − 1. -/
def takacsStep (n : ℕ) (prev : ∀ j, j < n → ℝ) : ℝ :=
  if h : 0 < n then
    (3 * (n : ℝ) - 4) / 4 * prev (n-1) (Nat.sub_lt h Nat.zero_lt_one) +
      ∑ j ∈ (Finset.Icc 1 (n-1)).attach,
        prev j.val (Nat.lt_of_le_of_lt (Finset.mem_Icc.mp j.property).2
          (Nat.sub_lt h Nat.zero_lt_one)) *
        prev (n - j.val) (Nat.sub_lt h (Finset.mem_Icc.mp j.property).1)
  else -(1 / 2)

/-- The sequence of excursion constants, starting with K₀ = −1/2. -/
def takacs : ℕ → ℝ := Nat.strongRec (motive := fun _ => ℝ) takacsStep

/-- The coefficient of degree j in the excursion series, as normalized in (3.2). -/
def weight (j : ℕ) : ℝ :=
  if j = 0 then 1 else
    4 * Real.sqrt Real.pi * (2 : ℝ) ^ (-(j : ℝ) / 2) * takacs j /
      Real.Gamma ((3 * (j : ℝ) - 1) / 2)

/-- The power series Ψ from (2.1). Only its values on the nonnegative axis enter the integral. -/
def psi (t : ℝ) : ℝ := ∑' j : ℕ, weight j * t^j

/-- The cubic F(x,z) in the exponential factor of (2.2). -/
def kernel (x z : ℝ) : ℝ := x^3 / 6 - z * x^2 / 2 + z^2 * x / 2

/-- The density integrated for the second moment in (2.2), with parameter z and variable x. -/
def integrand (z x : ℝ) : ℝ :=
  x ^ (-(1/2 : ℝ)) * psi (x ^ (3/2 : ℝ)) * Real.exp (-kernel x z) /
    Real.sqrt (2 * Real.pi)

/-- The susceptibility profile f₂ in (2.2), integrated over the positive real axis. -/
def profile (z : ℝ) := ∫ x in Ioi (0 : ℝ), integrand z x

/-- The lower endpoint in Theorem 1.1. -/
def lower : ℝ := 1008817680289224 / 1000000000000000
/-- The upper endpoint in Theorem 1.1. -/
def upper : ℝ := 1008817680289225 / 1000000000000000
/-- The lower endpoint in the first row of Table 1. -/
def tightL : ℝ := 1008817680289224291912063856 / 10^27
/-- The upper endpoint in the first row of Table 1. -/
def tightU : ℝ := 1008817680289224291912063857 / 10^27

/-- The point z is the unique stationary point and global maximizer of g.
The derivative is positive on the left and negative on the right, and the
second derivative is strictly negative at z. -/
structure Peak (g : ℝ → ℝ) (z : ℝ) : Prop where
  bracket : z ∈ Ioo lower upper
  critical : deriv g z = 0
  only : ∀ x, deriv g x = 0 → x = z
  left : ∀ x, x < z → 0 < deriv g x
  right : ∀ x, z < x → deriv g x < 0
  curvature : deriv (deriv g) z < 0
  maximum : ∀ x, x ≠ z → g x < g z

/-- Theorem 1.1 and the strict enclosure in Table 1. The logarithmic derivative
of the profile has a single peak, strictly between two rationals one unit
apart in the 27th decimal place. In particular the peak lies to the right of 1. -/
theorem theorem11 :
    ∃ z, Peak (deriv (Real.log ∘ profile)) z ∧ z ∈ Ioo tightL tightU := by sorry

end Susceptibility.Graph
