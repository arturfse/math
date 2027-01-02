module
public import Reference.Frames

-- Comparator reference only. The polynomial model for the circle question.
@[expose] public section
noncomputable section
open Finset Filter Topology
open scoped ContDiff
namespace Conic
open MvPolynomial
abbrev Form := MvPolynomial (Fin 3) ℝ
def lap (p : Form) : Form := pderiv 0 (pderiv 0 p) + pderiv 1 (pderiv 1 p) + pderiv 2 (pderiv 2 p)
def F (i : Fin 3) (α β a b c : ℝ) : Form :=
  X i * (C α * X 0 ^ 2 + C β * X 1 ^ 2 + X 2 ^ 2) * (C a * X 0 ^ 2 + C b * X 1 ^ 2 + C c * X 2 ^ 2)

end Conic
