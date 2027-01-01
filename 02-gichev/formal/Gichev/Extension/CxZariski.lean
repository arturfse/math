module

public import Gichev.Extension.CxCertificate

@[expose] public section

noncomputable section
namespace Extremal.Cx
open MvPolynomial Finset Module Filter Topology
open ForgetDB.Harmonics.Signed.Gichev.Higher

variable {ι J κ : Type} [Fintype κ] {k : ι} {S : (κ → ℂ) → Set (ι → ℂ)}
    {r n : ℕ} {p q : Poly ι}

def AffineRelation (S : (κ → ℂ) → Set (ι → ℂ)) (k : ι) (n : ℕ) (p : Poly ι) : Prop :=
  ∃ (a : κ → Poly ι) (b : Poly ι), (∀ i, (a i).IsHomogeneous n) ∧
    b.IsHomogeneous (n-1) ∧ ∀ t, ∀ z ∈ S t,
      eval z p + ∑ i, t i * eval z (a i) = z k * eval z b

lemma AffineRelation.add (hp : AffineRelation S k n p) (hq : AffineRelation S k n q) :
    AffineRelation S k n (p+q) := by
  obtain ⟨a,b,ha,hb,h⟩ := hp
  obtain ⟨c,d,hc,hd,h'⟩ := hq
  refine ⟨fun i => a i + c i,b+d,fun i => (ha i).add (hc i),hb.add hd,fun t z hz => ?_⟩
  simp only [map_add,mul_add,sum_add_distrib]
  linear_combination h t z hz + h' t z hz

lemma AffineRelation.mul (hp : AffineRelation S k n p) (hn : 0 < n) (hq : q.IsHomogeneous r) :
    AffineRelation S k (r+n) (q*p) := by
  obtain ⟨a,b,ha,hb,h⟩ := hp
  refine ⟨fun i => q * a i,q*b,fun i => hq.mul (ha i),
    by rw [show r+n-1=r+(n-1) by omega];exact hq.mul hb,fun t z hz => ?_⟩
  simp only [map_mul]
  have H : ∑ i, t i * (eval z q * eval z (a i)) = eval z q * ∑ i, t i * eval z (a i) := by
    rw [mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_left_comm ..
  rw [H]
  linear_combination eval z q * h t z hz

lemma AffineRelation.coord (S : (κ → ℂ) → Set (ι → ℂ)) (k : ι) :
    AffineRelation S k 1 (X k) :=
  ⟨fun _ => 0,C 1,fun _ => isHomogeneous_zero _ _ _,isHomogeneous_C _ _,by simp⟩

theorem powers_test [Fintype ι] (d : ι → ℕ) (hd : ∀ i, 0 < d i)
    (h : ∀ i, AffineRelation S k (d i) (X i ^ d i)) :
    ∃ G : Poly κ, eval 0 G = 1 ∧ ∀ t, eval t G ≠ 0 →
      Reduction k (S t) (∑ i, (d i - 1)) := by
  let m := (∑ i, (d i - 1)) + 1
  have aux (q : Poly ι) (hq : q.IsHomogeneous m) : AffineRelation S k m q := by
    induction hq using IsWeightedHomogeneous.induction_on with
    | zero => exact ⟨fun _ => 0,0,fun _ => isHomogeneous_zero _ _ _,
        isHomogeneous_zero _ _ _,by simp⟩
    | add p q _ _ a b => exact a.add b
    | monomial w c hw =>
      have hw : w.degree = m := by rw [Finsupp.degree_eq_weight_one];exact hw
      obtain ⟨j,hj⟩ : ∃ j, d j ≤ w j := by
        by_contra! h'
        have hh : ∑ i, w i ≤ ∑ i, (d i - 1) :=
          Finset.sum_le_sum fun i _ => Nat.le_sub_one_of_lt (h' i)
        rw [←Finsupp.degree_eq_sum,hw] at hh
        exact (Nat.not_succ_le_self _) hh
      obtain ⟨u,hu⟩ := exists_add_of_le (Finsupp.single_le_iff.mpr hj)
      rw [add_comm] at hu
      rw [hu,map_add,Finsupp.degree_single] at hw
      rw [hu,monomial_add_single,←hw]
      exact (h j).mul (hd j) (isHomogeneous_monomial _ rfl)
  apply reduction_test
  intro q
  obtain ⟨a,b,ha,hb,h'⟩ := aux q.val q.property
  exact ⟨fun i => ⟨a i,ha i⟩,⟨b,hb⟩,fun t z hz => by simp only [atPoint_eq];exact h' t z hz⟩

def zeroSet (p : J → Poly ι) : Set (ι → ℂ) := {z | ∀ j, eval z (p j) = 0}

def affine (q : J → Poly ι) (F : κ → J → Poly ι) (t : κ → ℂ) (j : J) : Poly ι :=
  q j + ∑ i, C (t i) * F i j

def Good [Fintype ι] (k : ι) (S : Set (ι → ℂ)) : Prop :=
  (normal k '' (S \ {0})).Finite ∧ (∀ z ∈ S, z ≠ 0 → z k ≠ 0) ∧
    {z ∈ S | ∑ i, (z i)^2 = 1}.Finite

/-- In arbitrary coefficient coordinates centered on a diagonal system,
the determinant gives a principal Zariski open subset of the good locus. -/
theorem zariski_open [Fintype ι] {e : Option J ≃ ι} {d : J → ℕ}
    {q : J → Poly ι} {F : κ → J → Poly ι} (hd : ∀ j, 0 < d j)
    (hq : Diagonal e d q) (hF : ∀ i j, (F i j).IsHomogeneous (d j)) :
    ∃ G : Poly κ, eval 0 G = 1 ∧ ∀ t, eval t G ≠ 0 →
      Good (e none) (zeroSet (affine q F t)) := by
  let S := fun t => zeroSet (affine q F t)
  let D : ι → ℕ := fun i => (e.symm i).elim 1 d
  have hD (i) : 0 < D i := by
    obtain ⟨j,rfl⟩ := e.surjective i
    cases j <;> simp [D,hd]
  have h (i) : AffineRelation S (e none) (D i) (X i ^ D i) := by
    obtain ⟨j,rfl⟩ := e.surjective i
    cases j with
    | none => simpa [D] using AffineRelation.coord S (e none)
    | some j =>
      simp only [D,Equiv.symm_apply_apply,Option.elim_some]
      obtain ⟨b,hb,hb'⟩ := hq j
      refine ⟨fun i => F i j,-b,fun i => hF i j,hb.neg,fun t z hz => ?_⟩
      have hh := hz j
      simp only [affine,hb',map_add,map_sum,map_mul,eval_C,eval_X] at hh
      rw [map_neg]
      linear_combination hh
  obtain ⟨G,hG,hG'⟩ := powers_test D hD h
  refine ⟨G,hG,fun t ht => ?_⟩
  have H := hG' t ht
  exact ⟨H.projective,fun _ hz => H.nonzero hz,H.quadric⟩

end Extremal.Cx
end
