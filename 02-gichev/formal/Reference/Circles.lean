module
public import Reference.Zeros

-- Comparator reference only. Finite unions of plane sections and the degree threshold.
@[expose] public section
noncomputable section
open Finset Filter Topology
open scoped ContDiff
namespace Conic
open MvPolynomial
def lin (u : Vec) : Form := C (u 0)*X 0 + C (u 1)*X 1 + C (u 2)*X 2
def Sections (S : Set Vec) : Prop :=
  ∃ A : Set (Vec × ℝ), A.Finite ∧ (∀ a ∈ A, a.1 ≠ 0) ∧
    ∀ z, z ∈ S ↔ unit z ∧ ∃ a ∈ A, eval z (lin a.1) = a.2
def Circular (S : Set Vec) := ∃ T B : Set Vec, Sections T ∧ B.Finite ∧ S = T ∪ B

-- Paper 5.1, row 12 of the statement index.
theorem not_circles : ∃ f g : Form, f.IsHomogeneous 5 ∧ g.IsHomogeneous 5 ∧ lap f = 0 ∧ lap g = 0 ∧
    LinearIndependent ℝ ![f, g] ∧
    ∀ P : Finset ((Fin 3 → ℝ) × ℝ), (∀ p ∈ P, p.1 ≠ 0) →
      ∃ z : Fin 3 → ℝ, z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2 = 1 ∧ eval z f = 0 ∧ eval z g = 0 ∧
        ∀ p ∈ P, p.1 0 * z 0 + p.1 1 * z 1 + p.1 2 * z 2 ≠ p.2 := by sorry

-- Paper 5.1, row 15 of the statement index.
theorem quintic_isolated :
    ∃ f g : Form, f.IsHomogeneous 5 ∧ g.IsHomogeneous 5 ∧ lap f = 0 ∧ lap g = 0 ∧
    LinearIndependent ℝ ![f,g] ∧ (isolated (zeroSet f g)).ncard = 14 ∧
    ∀ P : Finset ((Fin 3 → ℝ) × ℝ), (∀ p ∈ P, p.1 ≠ 0) →
      ∃ z ∈ zeroSet f g, ∀ p ∈ P, p.1 0*z 0 + p.1 1*z 1 + p.1 2*z 2 ≠ p.2 := by sorry

-- Paper 5.1, row 15 of the statement index.
theorem circles_iff (n : ℕ) :
    (∀ f g : Form, f.IsHomogeneous n → g.IsHomogeneous n →
      lap f=0 → lap g=0 → LinearIndependent ℝ ![f,g] → Circular (zeroSet f g)) ↔ n ≤ 4 := by sorry

end Conic
