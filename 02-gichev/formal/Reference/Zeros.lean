module
public import Reference.Quintics

-- Comparator reference only. The unit sphere, common zeros and isolated points.
@[expose] public section
noncomputable section
open Finset Filter Topology
open scoped ContDiff
namespace Conic
open MvPolynomial
def unit (z : Fin 3 → ℝ) := z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2 = 1
def zeroSet (f g : Form) : Set (Fin 3 → ℝ) :=
  {z | unit z ∧ eval z f = 0 ∧ eval z g = 0}
def isolated (S : Set (Fin 3 → ℝ)) := {v | v ∈ S ∧ ∀ᶠ u in 𝓝 v, u ∈ S → u = v}
abbrev Vec := Fin 3 → ℝ

end Conic
