module
public import Reference.Transversality

-- Comparator reference only. Odd maps and equal-degree systems in higher dimensions.
@[expose] public section
noncomputable section
open Finset Filter Topology
open scoped ContDiff
namespace OddZero
abbrev V (n : ℕ) := Fin n → ℝ

-- Paper 4.1, row 11 of the statement index.
theorem odd_zero {m : ℕ} [NeZero m] (f : V (m+1) → V m) (hf : Continuous f) (ho : ∀ x, f (-x) = -f x) :
    ∃ x, x ≠ 0 ∧ f x = 0 := by sorry

end OddZero
namespace ForgetDB.Harmonics.Signed.Gichev.Higher
open MvPolynomial
abbrev Poly (ι : Type) := MvPolynomial ι ℂ
def Solid {ι : Type} [Fintype ι] (n : ℕ) (p : Poly ι) :=
  p.IsHomogeneous n ∧ ∑ i, pderiv i (pderiv i p) = 0
abbrev Vars (j : ℕ) := Fin 4 ⊕ Fin j
end ForgetDB.Harmonics.Signed.Gichev.Higher
namespace Extremal
open MvPolynomial ForgetDB.Harmonics.Signed.Gichev.Higher
variable {ι J : Type} [Fintype ι]
def val (p : Poly ι) (x : ι → ℝ) : ℝ := (eval (fun i => (x i : ℂ)) p).re
def Roots (p : J → Poly ι) (x : ι → ℝ) : Prop :=
  (∑ i, (x i)^2) = 1 ∧ ∀ j, val (p j) x = 0
abbrev Rows (j : ℕ) := Fin 3 ⊕ Fin j
abbrev Space (j : ℕ) := Vars j → ℝ
def Z {j : ℕ} (x : Space j) : ℂ := ⟨x (.inl 0),x (.inl 1)⟩
def axisPt (j : ℕ) : Space j := Pi.single (.inl 3) 1
def along (x v : ι → ℝ) (t : ℝ) := x + t • v
def Simple (p : J → Poly ι) (x : ι → ℝ) :=
  ∀ v : ι → ℝ, (∑ i, x i*v i)=0 →
    (∀ i, HasDerivAt (fun t => val (p i) (along x v t)) 0 0) → v = 0
def Harm (j n : ℕ) (p : Rows j → Poly (Vars j)) := ∀ i, Solid n (p i)

-- Paper 4.1, row 11 of the statement index.
theorem sphere_min (j n : ℕ) (hn : 0 < n) :
    (Even n → ∃ p, Harm j n p ∧ ∀ x, ¬Roots p x) ∧
    (Odd n → (∀ p, Harm j n p → ∃ x, x ≠ -x ∧ Roots p x ∧ Roots p (-x)) ∧
      ∃ p, Harm j n p ∧ (∀ x, Roots p x ↔ x = axisPt j ∨ x = -axisPt j) ∧
         ∀ x, Roots p x → Simple p x) := by sorry

end Extremal
namespace Extremal.Cx
open MvPolynomial ForgetDB.Harmonics.Signed.Gichev.Higher
variable {ι J : Type}
def realPoly (p : Poly ι) : Poly ι :=
  C ((2:ℂ)⁻¹) * (p + MvPolynomial.map (starRingEnd ℂ) p)
def common (p : J → Poly ι) : Set (ι → ℂ) := {z | ∀ j, eval z (realPoly (p j)) = 0}
def quadric [Fintype ι] (p : J → Poly ι) : Set (ι → ℂ) :=
  {z ∈ common p | ∑ i, (z i)^2 = 1}
abbrev Points (ι : Type) [Fintype ι] := {x : ι → ℝ // ∑ i, (x i)^2 = 1}
def restrict [Fintype ι] (p : Poly ι) (x : Points ι) := val p x.val

-- Paper 4.2, row 23 of the statement index.
theorem sphere_min_complex (j n : ℕ) (hn : 0 < n) :
    (Even n → ∃ p, Harm j n p ∧ (quadric p).Finite ∧
      LinearIndependent ℝ (fun i => restrict (p i)) ∧ ∀ x, ¬Roots p x) ∧
    (Odd n → (∀ p, Harm j n p → ∃ x, x ≠ -x ∧ Roots p x ∧ Roots p (-x)) ∧
      ∃ p, Harm j n p ∧ (quadric p).Finite ∧
        LinearIndependent ℝ (fun i => restrict (p i)) ∧
        (∃ y, y ≠ -y ∧ ∀ x, Roots p x ↔ x = y ∨ x = -y) ∧
        ∀ x, Roots p x → Simple p x) := by sorry

end Extremal.Cx
