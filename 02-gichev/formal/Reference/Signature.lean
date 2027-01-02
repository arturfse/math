module
public import Reference.Signed

-- Comparator reference only. The quotient algebra and the two signature identities.
@[expose] public section
noncomputable section
open Finset Filter Topology
open scoped ContDiff
namespace ForgetDB.Harmonics.Signed.Gichev.ELK
open MvPolynomial Module
variable {n m : ℕ} {f g h : Form} {a b : ℝ} {F G : Form} {P : Type}
abbrev relations (f g : Form) := Ideal.span ({f,g} : Set Form)
def Plane (u v : ℝ) : Form := X 2 + C u * X 0 + C v * X 1
def Regular (f g h : Form) : Prop :=
  ∀ p : Form, h * p ∈ relations f g → p ∈ relations f g
structure SectionData (n : ℕ) (f g : Form) (a b : ℝ) : Prop where
  hn : 0 < n
  hf : f.IsHomogeneous n
  hg : g.IsHomogeneous n
  f0 : f ≠ 0
  g0 : g ≠ 0
  fg : IsRelPrime f g
  reg : Regular f g (Plane a b)
abbrev SpaceA := QuotientSpace
structure Lift (n m : ℕ) (f g : Form) where
  red : Form →ₗ[ℝ] SpaceA n
  give : SpaceA n →ₗ[ℝ] Form
  degree : ∀ x, (give x).IsHomogeneous m
  section_eq : ∀ x, red (give x) = x
  exact_eq : ∀ p : Form, p.IsHomogeneous m → (red p = 0 ↔ p ∈ relations f g)
structure ProductData (B : Lift n m f g) (h F G : Form) where
  scale : ℝ → ℝ
  reduce : ℝ → Form →ₗ[ℝ] (SpaceA n)
  atZero : scale 0 = 1
  cont : Continuous scale
  continuous : ∀ p : Form, Continuous fun t => reduce t p
  relation : ∀ t (p : Form), p.IsHomogeneous (m+m) →
    scale t • p - h^m * B.give (reduce t p) ∈ relations (deformation f F t) (deformation g G t)
def form {B : Lift n m f g} (K : ProductData B h F G) (L : Dual ℝ (SpaceA n)) : LinearMap.BilinForm ℝ (SpaceA n) :=
  LinearMap.mk₂ ℝ (fun x y => L (K.reduce 0 (B.give x * B.give y)))
    (by intros;simp [add_mul]) (by intros;simp)
    (by intros;simp [mul_add]) (by intros;simp)
abbrev MatrixForm (V : Type) [AddCommGroup V] [Module ℝ V] := LinearMap.BilinForm ℝ V
def Positive {A : Type} [AddCommGroup A] [Module ℝ A] (q : MatrixForm A) (k : ℕ) :=
  ∃ E : (Fin k → ℝ) →ₗ[ℝ] A, ∀ x, x ≠ 0 → 0 < q (E x) (E x)
def HasSignature {A : Type} [AddCommGroup A] [Module ℝ A] (q : MatrixForm A) (s : ℤ) :=
  ∃ r t : ℕ, r+t = finrank ℝ A ∧ s = (r:ℤ)-t ∧ Positive q r ∧ Positive (-q) t
abbrev top (n : ℕ) := n-1+(n-1)
def weights (D : Chart P n f g) (B : Lift n (top n) f g) (L : Dual ℝ (SpaceA n)) (i : P) :=
  L (B.red (D.rows i).det)
def degreeSum [Fintype P] (w : P → ℝ) (d : P → ℤ) := ∑ i, sgn (w i)*d i

-- Paper 3.5, row 9 of the statement index.
theorem elk_formula [Fintype P] (D : Chart P n f g) [DecidableEq P]
    (hn : 0 < n) (hf : f.IsHomogeneous n) (hg : g.IsHomogeneous n)
    (hF : F.IsHomogeneous n) (hG : G.IsHomogeneous n) (near : Nearby D F G)
    (R : Motion n (top n) f g F G) (B : Lift n (top n) f g) (hR : B.red=R.reduce 0)
    (K : ProductData B h F G) (L : Dual ℝ (SpaceA n))
    (hL : ∀ i, weights D B L i ≠ 0) (hnd : Function.Injective (form K L)) :
    HasSignature (form K L) (degreeSum (weights D B L) D.degree) := by sorry

-- Paper 3.5, row 9 of the statement index.
theorem moment_signature [Fintype P] (D : Chart P n f g) [DecidableEq P]
    (hn : 0 < n) (hf : Harmonic n f) (hg : Harmonic n g)
    (d : SectionData n f g a b)
    (hF : F.IsHomogeneous n) (hG : G.IsHomogeneous n) (near : Nearby D F G)
    (R : Motion n (top n) f g F G) (B : Lift n (top n) f g) (hR : B.red=R.reduce 0)
    (K : ProductData B (Plane a b) F G) :
    ∃ V : Dual ℝ (SpaceA n), HasSignature (form K V) (count D.moment D.degree) ∧
      Positive (form K V) (n*(n+1)/2) := by sorry

end ForgetDB.Harmonics.Signed.Gichev.ELK
open ForgetDB.Harmonics.Signed in

-- Paper 3.8, row 10 of the statement index.
theorem sphere_two_distinct (n : ℕ) (hn : 0 < n) :
    (∀ p q, Harmonic n p → Harmonic n q → (2 : ℕ∞) ≤ ENat.card (SphereZero p q)) ∧
    ∃ p q, Harmonic n p ∧ Harmonic n q ∧ ENat.card (SphereZero p q) = 2 := by sorry
