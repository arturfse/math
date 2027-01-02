module
public import Reference.Transversality
public import Reference.Lifts

-- Comparator reference only. Exact minima on the two-sphere and simultaneous attainment.
@[expose] public section
noncomputable section
open Finset Filter Topology
open scoped ContDiff
namespace SplitRoots
open ForgetDB.Harmonics.Signed ForgetDB.Harmonics.Signed.Gichev
def minimum (n m : ℕ) := if n=m then 2*n else if Odd n ∧ Odd m then 2 else 0
def Achieves (n m c : ℕ) :=
  ∃ p q, Harmonic n p ∧ Harmonic m q ∧ Finite (SphereZero p q) ∧
    Nat.card (SphereZero p q) = c ∧ ∀ z : SphereZero p q, TransverseAt p q z.val

-- Paper 4.1, row 11 of the statement index.
theorem sphere_table (n m : ℕ) (hn : 0 < n) :
    Achieves n m (minimum n m) ∧
    ∀ p q, Harmonic n p → Harmonic m q → ∀ [Finite (SphereZero p q)],
      (∀ z : SphereZero p q, TransverseAt p q z.val) →
        minimum n m ≤ Nat.card (SphereZero p q) := by sorry

namespace Joint
def GoodPair (n : ℕ) (u v : Form) :=
  Finite (SphereZero u v) ∧ Nat.card (SphereZero u v) = n ∧
    ∀ z : SphereZero u v, TransverseAt u v z.val
def RegularNodal (u : Form) :=
  ∀ z : Sphere, value u z = 0 →
    ∃ (A : Space →L[ℝ] ℝ) (v : Space), Differential u z A ∧ inner ℝ z.val v = 0 ∧ A v ≠ 0

-- Paper 4.2, row 23 of the statement index.
theorem sphere_table_complex (n m : ℕ) (hn : 0 < n) (hm : 0 < m) :
    (∃ p q, Harmonic n p ∧ Harmonic m q ∧ (complexPair p q).Finite ∧
      LinearIndependent ℝ ![p,q] ∧ GoodPair (minimum n m) p q) ∧
    ∀ p q, Harmonic n p → Harmonic m q → (complexPair p q).Finite →
      (∀ z : SphereZero p q, TransverseAt p q z.val) →
        minimum n m ≤ Nat.card (SphereZero p q) := by sorry

-- Paper 4.3, row 22 of the statement index.
theorem full_list {ι : Type} [Finite ι] (d : ι → ℕ) (h : ∀ i, 0 < d i) :
    ∃ p : ι → Form, (∀ i, Harmonic (d i) (p i)) ∧ (∀ i, RegularNodal (p i)) ∧
      (∀ i j, i ≠ j → GoodPair (minimum (d i) (d j)) (p i) (p j)) ∧
      (∀ i j k, i ≠ j → i ≠ k → j ≠ k →
        ∀ z, value (p i) z = 0 → value (p j) z = 0 → value (p k) z ≠ 0) ∧
      (∀ n, {i | d i = n}.ncard ≤ 2*n+1 → LinearIndepOn ℝ p {i | d i = n}) ∧
      (∀ n, {i | d i = n}.ncard = 2*n+1 →
        ∀ q, Harmonic n q → q ∈ Submodule.span ℝ (p '' {i | d i = n})) := by sorry

end Joint
end SplitRoots
