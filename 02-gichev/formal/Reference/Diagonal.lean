module
public import Reference.Circles

-- Comparator reference only. Frames and quadratic divisors of quintic harmonics.
@[expose] public section
noncomputable section
open Finset Filter Topology
open scoped ContDiff
namespace Conic
open MvPolynomial
def A (a b : ℝ) := a*(3*a+b+5)
def Cc (a b : ℝ) := 7*a+b+1
def B (a b : ℝ) := -3*A a b - (3*a+b+6)*Cc a b
def U (a b : ℝ) := F 0 a b (A a b) (B a b) (Cc a b)
def V (a b : ℝ) := F 1 a b (B b a) (A b a) (Cc b a)
structure Simple (a b c : ℝ) : Prop where
  na : a ≠ 0
  nb : b ≠ 0
  nc : c ≠ 0
  ab : a ≠ b
  ac : a ≠ c
  bc : b ≠ c
open ForgetDB.Harmonics.Signed (Space)
open ForgetDB.Harmonics.Angular.Cartesian (axes)
abbrev Frame := Fin 3 → Space
def rotate (e : Frame) : Form →ₐ[ℝ] Form := aeval (axes e)
end Conic
