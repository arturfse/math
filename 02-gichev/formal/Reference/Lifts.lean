module
public import Reference.Affine

-- Comparator reference only. Spherical common zeros, their affine lifts and their multiplicities.
@[expose] public section
noncomputable section
open Finset Filter Topology
open scoped ContDiff
namespace ForgetDB.Harmonics.Signed
open MvPolynomial Real unitInterval MeasureTheory
abbrev SphereZero (f g : Form) := {z : Sphere // value f z = 0 ∧ value g z = 0}
def coords := EuclideanSpace.equiv (Fin 3) ℝ
def pointOf (z : Sphere) : Point :=
  let v := coords z.val
  (v 0 / v 2, v 1 / v 2)
def NoRealInfinity (f g : Form) : Prop :=
  ∀ z : SphereZero f g, coords z.val.val 2 ≠ 0
def multiplicity {f g : Form} (z : SphereZero f g) : ℕ :=
  orderAt (pointOf z.val) f * orderAt (pointOf z.val) g

end ForgetDB.Harmonics.Signed
