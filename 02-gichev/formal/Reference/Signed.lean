module
public import Reference.Lifts
public import Reference.Deformation
public import Reference.Frames

-- Comparator reference only. Signed sums, regular branches, local winding and global bounds.
@[expose] public section
noncomputable section
open Finset Filter Topology
open scoped ContDiff
namespace ForgetDB.Harmonics.Signed.Gichev
variable {P : Type} {n : ℕ} {f g : Form}
def Chain [Fintype P] (D : Chart P n f g) : Prop :=
  let k := fun i => orderAt (D.center i) f
  let l := fun i => orderAt (D.center i) g
  (n : ℤ) ≤ count D.moment D.degree ∧
  count D.moment D.degree ≤ ∑ i, |D.degree i| ∧
  (∑ i, |D.degree i|) ≤ ∑ i, ((min (k i) (l i) : ℕ) : ℤ) ∧
  (∑ i, ((min (k i) (l i) : ℕ) : ℤ)) ≤ ∑ i, (k i : ℤ) * l i ∧
  2 * n ≤ ∑ᶠ z : SphereZero f g, multiplicity z

-- Paper 3.2 and 3.4, row 8 of the statement index.
theorem signed_bound [Fintype P] (hn : 0 < n) (hf : Harmonic n f) (hg : Harmonic n g)
    (hi : NoRealInfinity f g) (D : Chart P n f g) : Chain D := by sorry

end ForgetDB.Harmonics.Signed.Gichev
namespace ForgetDB.Harmonics.Signed.Gichev
open MvPolynomial unitInterval Real Angular.Cartesian
open Angular (Coeff)
abbrev Triple (K : Type) := Fin 3 → K
def Winds (f : I → ℂ) (d : ℤ) : Prop :=
  (∀ t, f t ≠ 0) ∧ ∃ a : I → ℝ, Continuous a ∧ a 1 - a 0 = d * (2*π) ∧
     ∀ t, (a t : Real.Angle) = ((f t).arg : Real.Angle)
def cross (a b : ℂ) := a.re*b.im-a.im*b.re
def localOrder (f : Form) (u : Sphere) := orderAt 0 (Law.inFrame frames u f)
def polarPoint (s t : ℝ) : Triple ℝ := ![sin s*cos t, sin s*sin t, cos s]
def Graph (H : ℝ → ℝ → ℝ) (t : ℝ) (φ : ℝ → ℝ) : Prop :=
  φ 0 = t ∧ DifferentiableAt ℝ φ 0 ∧
  ∀ᶠ w : ℝ × ℝ in 𝓝 (0,t), w.1 ≠ 0 → (H w.1 w.2 = 0 ↔ φ w.1 = w.2)
def poleRay (s t : ℝ) : Sphere :=
  ⟨coords.symm (polarPoint s t),by
    rw [Metric.mem_sphere,dist_zero_right,← sq_eq_sq₀ (norm_nonneg _) zero_le_one,
      EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_three]
    change (sin s*cos t)^2+(sin s*sin t)^2+cos s^2=1^2
    rw [mul_pow,mul_pow,← mul_add,cos_sq_add_sin_sq,mul_one,sin_sq_add_cos_sq,one_pow]⟩
def ray (z : Sphere) (s t : ℝ) : Sphere :=
  move (axesRotation frames z).symm (poleRay s t)
def alongRay (f : Form) (z : Sphere) (s t : ℝ) := value f (ray z s t)
def Directions (f : Form) (z : Sphere) : Set ℝ :=
  {t | t ∈ Set.Ico (0:ℝ) π ∧ ∃ φ, Graph (alongRay f z) t φ}
def branches (f : Form) (z : Sphere) := Nat.card (Directions f z)

-- Paper 2.1, row 7 of the statement index.
theorem branches_order {n : ℕ} {f : Form} {z : Sphere} (hf : Harmonic n f) (hn : f ≠ 0) (hz : value f z = 0) :
    (Directions f z).Finite ∧ branches f z = localOrder f z := by sorry

def nodalLines (f : Form) (z : Sphere) : Set (Submodule ℝ Space) :=
  {L | ∃ γ : ℝ → Sphere, ∃ v : Space,
    γ 0 = z ∧ v ≠ 0 ∧ HasDerivAt (fun t => (γ t).val) v 0 ∧
    (∀ᶠ s in 𝓝 (0:ℝ), ContDiffAt ℝ ∞ (fun t => (γ t).val) s ∧ value f (γ s) = 0) ∧
    L = ℝ ∙ v}

-- Paper 2.1, row 7 of the statement index.
theorem line_count {f : Form} {z : Sphere} {n : ℕ} (hf : Harmonic n f) (hfn : f ≠ 0) (hz : value f z = 0) :
    (nodalLines f z).Finite ∧ Nat.card (nodalLines f z) = branches f z := by sorry

abbrev Signal := ℝ → ℝ → ℝ
def Tone (F : Signal) (k : ℕ) : Prop :=
  ContDiff ℝ 1 (Function.uncurry F) ∧
  (∀ᶠ s in 𝓝[>] (0:ℝ), F s (((2 : ℕ) : ℝ) * π) = F s 0) ∧
  ∃ a α : ℝ, a ≠ 0 ∧ ∀ t, F 0 t = a * cos ((k:ℝ)*t - α)
def tracePair (F G : Signal) (s : ℝ) (t : I) : ℂ :=
  ⟨F s (((2 : ℕ) : ℝ) * π*t), G s (((2 : ℕ) : ℝ) * π*t)⟩

-- Paper 2.2 and 2.4, row 1 of the statement index.
theorem winding_gcd (F G : Signal) (k l : ℕ) (hf : Tone F k) (hg : Tone G l)
    (hk : 0 < k) (hl : 0 < l) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ d : ℤ, Winds (tracePair F G s) d → d.natAbs ≤ Nat.gcd k l := by sorry

def polarTrace (f g : Form) (s : ℝ) (t : I) : ℂ :=
  ⟨eval (polarPoint s (((2 : ℕ) : ℝ) * π*t)) f,eval (polarPoint s (((2 : ℕ) : ℝ) * π*t)) g⟩

-- Paper 2.2 and 2.4, row 1 of the statement index.
theorem sharp_orders (k l : ℕ) (hk : 0 < k) (hl : 0 < l) :
    ∃ (N : ℕ) (f g : Form), 0 < N ∧ Harmonic N f ∧ Harmonic N g ∧
      onChart f 0 = 0 ∧ onChart g 0 = 0 ∧ orderAt 0 f = k ∧ orderAt 0 g = l ∧
      ∀ᶠ s in 𝓝[>] (0:ℝ), Winds (polarTrace f g s) (-(Nat.gcd k l:ℤ)) := by sorry

variable {n : ℕ} {f g : Form}

-- Paper 1.1, row 6 of the statement index.
theorem gichev_complete {n : ℕ} {f g : Form} (hn : 0 < n)
    (hf : Harmonic n f) (hg : Harmonic n g) :
    Infinite (SphereZero f g) ∨
    (Finite (SphereZero f g) ∧
     (∀ z : SphereZero f g,
       ((nodalLines f z.val).Finite ∧ 0 < Nat.card (nodalLines f z.val) ∧
           Nat.card (nodalLines f z.val) ≤ n) ∧
       ((nodalLines g z.val).Finite ∧ 0 < Nat.card (nodalLines g z.val) ∧
           Nat.card (nodalLines g z.val) ≤ n)) ∧
     (2*n ≤ ∑ᶠ z : SphereZero f g, Nat.gcd
       (Nat.card (nodalLines f z.val)) (Nat.card (nodalLines g z.val))) ∧
     ((∑ᶠ z : SphereZero f g, Nat.gcd
       (Nat.card (nodalLines f z.val)) (Nat.card (nodalLines g z.val))) ≤
       ∑ᶠ z : SphereZero f g, Nat.card (nodalLines f z.val) * Nat.card (nodalLines g z.val)) ∧
     (2*n ≤ ∑ᶠ z : SphereZero f g,
       Nat.card (nodalLines f z.val) * Nat.card (nodalLines g z.val))) := by sorry

-- Paper 1.1, row 4 of the statement index.
theorem sphere_gcd (hn : 0 < n) (hf : Harmonic n f) (hg : Harmonic n g)
    [Finite (SphereZero f g)] :
    2*n ≤ ∑ᶠ z : SphereZero f g,
      Nat.gcd (Nat.card (nodalLines f z.val)) (Nat.card (nodalLines g z.val)) := by sorry

-- Paper 1.1, row 4 of the statement index.
theorem sphere_gcd_signature (hn : 0 < n) (hf : Harmonic n f) (hg : Harmonic n g)
    [Finite (SphereZero f g)] :
    2*n ≤ ∑ᶠ z : SphereZero f g,
      Nat.gcd (Nat.card (nodalLines f z.val)) (Nat.card (nodalLines g z.val)) := by sorry

-- Paper 1.1 and 1.2, row 5 of the statement index.
theorem sphere_coprime_count (hn : 0 < n) (hf : Harmonic n f) (hg : Harmonic n g)
    [Finite (SphereZero f g)]
    (hp : ∀ z : SphereZero f g,
      Nat.Coprime (Nat.card (nodalLines f z.val)) (Nat.card (nodalLines g z.val))) :
    2*n ≤ Nat.card (SphereZero f g) := by sorry

-- Paper 3.2 and 3.4, row 8 of the statement index.
theorem sphere_minimum (hn : 0 < n) (hf : Harmonic n f) (hg : Harmonic n g)
    [Finite (SphereZero f g)] :
    2*n ≤ ∑ᶠ z : SphereZero f g,
      min (Nat.card (nodalLines f z.val)) (Nat.card (nodalLines g z.val)) := by sorry

-- Paper 1.1 and 1.2, row 5 of the statement index.
theorem sphere_gcd_sharp (hn : 0 < n) :
    ∃ f g, Harmonic n f ∧ Harmonic n g ∧ Nat.card (SphereZero f g) = 2 ∧
      (∑ᶠ z : SphereZero f g,
        Nat.gcd (Nat.card (nodalLines f z.val)) (Nat.card (nodalLines g z.val))) = 2*n := by sorry

-- Paper 3.8, row 10 of the statement index.
theorem two_zeros_iff (hn : 0 < n) (hf : Harmonic n f) (hg : Harmonic n g) :
    Nat.card (SphereZero f g) = 2 ↔
      ∃ (p : Sphere) (a b : Coeff), Angular.det a b ≠ 0 ∧
        Law.inFrame frames p f = solid n a ∧ Law.inFrame frames p g = solid n b := by sorry

-- Paper 3.7, row 14 of the statement index.
theorem equality_signs {P : Type} [Fintype P]
    (hn : 0 < n) (hf : Harmonic n f) (hg : Harmonic n g)
    (hi : NoRealInfinity f g) (D : Chart P n f g)
    (he : (∑ᶠ z : SphereZero f g,
      Nat.gcd (Nat.card (nodalLines f z.val)) (Nat.card (nodalLines g z.val))) = 2*n) :
    ∀ i, |D.degree i| = (Nat.gcd (orderAt (D.center i) f) (orderAt (D.center i) g) : ℤ)
      ∧ 0 < D.moment i * D.degree i := by sorry

namespace Projective
def anti (z : Sphere) : Sphere :=
  ⟨-z.val,by simp⟩
def point (z : Sphere) : Set Sphere := {z,anti z}
abbrev Zeros (f g : Form) := ↥(Set.range (fun z : SphereZero f g => point z.val))
def representative (p : Zeros f g) : SphereZero f g :=
  Classical.choose p.property
def weight (p : Zeros f g) : ℕ :=
  Nat.gcd (Nat.card (nodalLines f (representative p).val))
    (Nat.card (nodalLines g (representative p).val))

-- Paper 3.7, row 20 of the statement index.
theorem projective_gcd (hn : 0 < n) (he : Even n) (hf : Harmonic n f) (hg : Harmonic n g)
    [Finite (Zeros f g)] : n ≤ ∑ᶠ p : Zeros f g, weight p := by sorry

-- Paper 3.7, row 20 of the statement index.
theorem one_iff (hn : 0 < n) (he : Even n) (hf : Harmonic n f) (hg : Harmonic n g) :
    Nat.card (Zeros f g) = 1 ↔
      ∃ (p : Sphere) (a b : Coeff), Angular.det a b ≠ 0 ∧
        Law.inFrame frames p f = solid n a ∧ Law.inFrame frames p g = solid n b := by sorry

end Projective

end ForgetDB.Harmonics.Signed.Gichev
