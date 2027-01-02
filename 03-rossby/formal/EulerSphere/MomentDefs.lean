module

public import EulerSphere.Monomials

@[expose] public section

/-! Even parts of powers of a linear form, and a diagonal quadratic form. -/

open MvPolynomial

noncomputable section
namespace EulerSphere

theorem avg_add (p q : R) : avg (p + q) = avg p + avg q := map_add avg p q

/-- The diagonal quadratic form `l₀x² + l₁y² + l₂z²`. -/
def Qd (l0 l1 l2 : ℝ) : R := C l0 * X 0 ^ 2 + C l1 * X 1 ^ 2 + C l2 * X 2 ^ 2

/-- Even part of `(b₀x + b₁y + b₂z)^(2j)` as a polynomial in `Bᵢ = bᵢ²`. -/
def Ev1 (B0 B1 B2 : ℝ) : R := C B0 * X 0 ^ 2 + C B1 * X 1 ^ 2 + C B2 * X 2 ^ 2
def Ev2 (B0 B1 B2 : ℝ) : R :=
  (C B0 * X 0 ^ 2) ^ 2 + (C B1 * X 1 ^ 2) ^ 2 + (C B2 * X 2 ^ 2) ^ 2
    + 6 * ((C B0 * X 0 ^ 2) * (C B1 * X 1 ^ 2) + (C B0 * X 0 ^ 2) * (C B2 * X 2 ^ 2)
      + (C B1 * X 1 ^ 2) * (C B2 * X 2 ^ 2))
def Ev3 (B0 B1 B2 : ℝ) : R :=
  (C B0 * X 0 ^ 2) ^ 3 + (C B1 * X 1 ^ 2) ^ 3 + (C B2 * X 2 ^ 2) ^ 3
    + 15 * ((C B0 * X 0 ^ 2) ^ 2 * (C B1 * X 1 ^ 2) + (C B0 * X 0 ^ 2) ^ 2 * (C B2 * X 2 ^ 2)
      + (C B1 * X 1 ^ 2) ^ 2 * (C B0 * X 0 ^ 2) + (C B1 * X 1 ^ 2) ^ 2 * (C B2 * X 2 ^ 2)
      + (C B2 * X 2 ^ 2) ^ 2 * (C B0 * X 0 ^ 2) + (C B2 * X 2 ^ 2) ^ 2 * (C B1 * X 1 ^ 2))
    + 90 * ((C B0 * X 0 ^ 2) * (C B1 * X 1 ^ 2) * (C B2 * X 2 ^ 2))
def Ev4 (B0 B1 B2 : ℝ) : R :=
  (C B0 * X 0 ^ 2) ^ 4 + (C B1 * X 1 ^ 2) ^ 4 + (C B2 * X 2 ^ 2) ^ 4
    + 28 * ((C B0 * X 0 ^ 2) ^ 3 * (C B1 * X 1 ^ 2) + (C B0 * X 0 ^ 2) ^ 3 * (C B2 * X 2 ^ 2)
      + (C B1 * X 1 ^ 2) ^ 3 * (C B0 * X 0 ^ 2) + (C B1 * X 1 ^ 2) ^ 3 * (C B2 * X 2 ^ 2)
      + (C B2 * X 2 ^ 2) ^ 3 * (C B0 * X 0 ^ 2) + (C B2 * X 2 ^ 2) ^ 3 * (C B1 * X 1 ^ 2))
    + 70 * ((C B0 * X 0 ^ 2) ^ 2 * (C B1 * X 1 ^ 2) ^ 2 + (C B0 * X 0 ^ 2) ^ 2 * (C B2 * X 2 ^ 2) ^ 2
      + (C B1 * X 1 ^ 2) ^ 2 * (C B2 * X 2 ^ 2) ^ 2)
    + 420 * ((C B0 * X 0 ^ 2) ^ 2 * (C B1 * X 1 ^ 2) * (C B2 * X 2 ^ 2)
      + (C B0 * X 0 ^ 2) * (C B1 * X 1 ^ 2) ^ 2 * (C B2 * X 2 ^ 2)
      + (C B0 * X 0 ^ 2) * (C B1 * X 1 ^ 2) * (C B2 * X 2 ^ 2) ^ 2)

end EulerSphere
