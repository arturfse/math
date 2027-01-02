module
public import Reference.Affine

-- Comparator reference only. Real transversality and the complex affine quadric.
@[expose] public section
noncomputable section
open Finset Filter Topology
open scoped ContDiff
namespace ForgetDB.Harmonics.Signed.Gichev
open MvPolynomial unitInterval Real Angular.Cartesian
open Angular (Coeff)
def Differential (f : Form) (z : Sphere) (A : Space →L[ℝ] ℝ) :=
  ∃ F : Space → ℝ, (∀ a : Sphere, F a.val = value f a) ∧ HasFDerivAt F A z.val
def TransverseAt (f g : Form) (z : Sphere) :=
  ∃ A B, Differential f z A ∧ Differential g z B ∧
    ∀ v, inner ℝ z.val v = 0 → A v = 0 → B v = 0 → v = 0
def complexPair (p q : Form) : Set (Fin 3 → ℂ) :=
  {w | (∑ i, w i ^ 2) = 1 ∧ eval₂Hom Complex.ofRealHom w p = 0 ∧
    eval₂Hom Complex.ofRealHom w q = 0}
end ForgetDB.Harmonics.Signed.Gichev
