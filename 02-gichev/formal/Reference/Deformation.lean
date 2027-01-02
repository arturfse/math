module
public import Reference.Affine

-- Comparator reference only. Deformations and nearby real and complex points.
@[expose] public section
noncomputable section
open Finset Filter Topology
open scoped ContDiff
namespace ForgetDB.Harmonics.Signed
open MvPolynomial Real unitInterval MeasureTheory
variable {P : Type} {n : ℕ} {f g : Form}
def Division.pt {K : Type} [NormedField K] (p : K × K) : Fin 3 → K := ![p.1,p.2,1]
abbrev slice (d : ℕ) := homogeneousSubmodule (Fin 3) ℝ d
def Slice.low (n m : ℕ) : Submodule ℝ Form := if n ≤ m then slice (m-n) else ⊥
def deformation (f F : Form) (t : ℝ) : Form := f + C t * F
structure Motion (n m : ℕ) (f g F G : Form) where
  reduce : ℝ → Form →ₗ[ℝ] QuotientSpace n
  continuous : ∀ p, Continuous (fun t => reduce t p)
  covers : ∀ z, ∃ p, p.IsHomogeneous m ∧ reduce 0 p = z
  exact_kernel : ∀ᶠ t in 𝓝 (0:ℝ), ∀ p : Form, p.IsHomogeneous m →
    (reduce t p = 0 ↔ ∃ a b : Slice.low n m,
      p = a.val * deformation f F t + b.val * deformation g G t)
open scoped ComplexConjugate
open Division (pt)
abbrev CPoint := ℂ × ℂ
def realPoint (p : Point) : CPoint := (p.1,p.2)
def conjugate (z : CPoint) : CPoint := (conj z.1, conj z.2)
def atC (z : CPoint) : Form →ₐ[ℝ] ℂ := aeval (pt z)
def jacC (f g : Form) (z : CPoint) : ℂ :=
  atC z (pderiv 0 f) * atC z (pderiv 1 g) - atC z (pderiv 1 f) * atC z (pderiv 0 g)
def SimpleAt (f g : Form) (z : CPoint) : Prop :=
  atC z f = 0 ∧ atC z g = 0 ∧ jacC f g z ≠ 0
abbrev RootIndex (r c : ℕ) := Fin r ⊕ Fin c × Bool
def rootAt {r c : ℕ} (x : Fin r → Point) (y : Fin c → CPoint) : RootIndex r c → CPoint :=
  Sum.elim (fun i => realPoint (x i)) (fun z => if z.2 then y z.1 else conjugate (y z.1))
structure Simple (n : ℕ) (f g : Form) where
  nr : ℕ
  nc : ℕ
  size : n*n = nr + 2*nc
  real : Fin nr → Point
  pair : Fin nc → CPoint
  distinct : Function.Injective (rootAt real pair)
  simple : ∀ i, SimpleAt f g (rootAt real pair i)
def Nearby {P : Type} [DecidableEq P] {n : ℕ} {f g : Form}
    (D : Chart P n f g) (F G : Form) : Prop :=
  ∀ ε > 0, ∃ t : ℝ, |t| < ε ∧
    ∃ (S : Simple n (deformation f F t) (deformation g G t)) (parent : Fin S.nr → P),
      (∀ i, dist (S.real i) (D.center (parent i)) < ε) ∧
      ∀ j, D.degree j = ∑ i ∈ univ.filter (fun i => parent i = j),
        sgn (jacobian (deformation f F t) (deformation g G t) (S.real i))
end ForgetDB.Harmonics.Signed
