module

public import Gichev.Extension.CxDensity

@[expose] public section

noncomputable section
namespace Extremal.Cx
open MvPolynomial Finset Module
open ForgetDB.Harmonics.Signed.Gichev.Higher

variable {ι J : Type} [Fintype ι]

def linear (a : ι → ℂ) : Poly ι := ∑ i, C (a i) * X i

lemma linear_deriv (a : ι → ℂ) (i : ι) : pderiv i (linear a) = C (a i) := by
  classical
  rw [linear,map_sum,Finset.sum_eq_single i]
  · rw [pderiv_C_mul,pderiv_X_self,mul_one]
  · intro j _ hj
    rw [pderiv_C_mul,pderiv_X_of_ne hj,mul_zero]
  · simp

theorem isotropic_power {a : ι → ℂ} (ha : ∑ i, (a i)^2 = 0) (n : ℕ) :
    Solid n (linear a ^ n) := by
  have he : (linear a).IsHomogeneous 1 :=
    IsHomogeneous.sum _ _ _ (fun i _ => (isHomogeneous_X _ _).C_mul _)
  refine ⟨by simpa using he.pow n,?_⟩
  let u := (n : Poly ι) * ((n-1 : ℕ) : Poly ι) * linear a ^ (n-1-1)
  have H (i) : pderiv i (pderiv i (linear a ^ n)) = u * C ((a i)^2) := by
    rw [pderiv_pow,linear_deriv,pderiv_mul,pderiv_mul,pderiv_pow,linear_deriv,map_pow]
    simp [u]
    ring
  simp only [H,←mul_sum,←map_sum,ha,map_zero,mul_zero]

def elementary [DecidableEq ι] : Set (ι → ℂ) :=
  {a | ∃ i j : ι, i ≠ j ∧ ∃ c : ℂ, c^2 = -1 ∧ a = Pi.single i 1 + Pi.single j c}

theorem elementary_isotropic [DecidableEq ι] {a : ι → ℂ} (ha : a ∈ elementary) :
    ∑ i, (a i)^2 = 0 := by
  obtain ⟨i,j,hij,c,hc,rfl⟩ := ha
  rw [←Finset.sum_subset (subset_univ ({i,j} : Finset ι)) (by
    intro k _ hk
    simp at hk
    simp [Pi.single_eq_of_ne hk.1,Pi.single_eq_of_ne hk.2]),sum_pair hij]
  simp [Pi.single_eq_of_ne hij,Pi.single_eq_of_ne hij.symm,hc]

theorem elementary_span [DecidableEq ι] [Nontrivial ι] :
    Submodule.span ℂ (elementary (ι:=ι)) = ⊤ := by
  apply top_unique
  rw [←(Pi.basisFun ℂ ι).span_eq]
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  obtain ⟨j,hj⟩ := exists_ne i
  let U := Submodule.span ℂ (elementary (ι:=ι))
  have h (c : ℂ) (hc : c^2 = -1) : Pi.single i 1 + Pi.single j c ∈ U :=
    Submodule.subset_span ⟨i,j,hj.symm,c,hc,rfl⟩
  have hp := h _ Complex.I_sq
  have hm := h (-Complex.I) (by rw [neg_sq,Complex.I_sq])
  have he := U.smul_mem ((2:ℂ)⁻¹) (U.add_mem hp hm)
  rw [add_add_add_comm,←Pi.single_add,←Pi.single_add,add_neg_cancel,Pi.single_zero,
    add_zero,←Pi.single_smul,smul_eq_mul,one_add_one_eq_two,inv_mul_cancel₀ two_ne_zero] at he
  rw [Pi.basisFun_apply]
  exact he

variable [Nontrivial ι] {z : ι → ℂ}

/-- A witness in each degree comes from one of the elementary waves. -/
theorem no_base_point (hz : z ≠ 0) (n : ℕ) :
    ∃ p : Poly ι, Solid n p ∧ eval z p ≠ 0 := by
  obtain ⟨i,hi⟩ : ∃ i, z i ≠ 0 := by
    by_contra! h
    exact hz (funext h)
  obtain ⟨j,hj⟩ := exists_ne i
  have he : ∃ c : ℂ, c^2 = -1 ∧ z i + c*z j ≠ 0 := by
    by_contra! h
    apply hi
    have H := h _ Complex.I_sq
    have H' := h (-Complex.I) (by rw [neg_sq,Complex.I_sq])
    linear_combination (H + H')/2
  obtain ⟨c,hc,hne⟩ := he
  exact ⟨wave i j c n,pure_wave hj.symm hc n,by rw [eval_wave];exact pow_ne_zero _ hne⟩

def complexForms (ι : Type) [Fintype ι] (d : J → ℕ) :
    Submodule ℂ ((j : J) → H ι (d j)) where
  carrier := {p | ∀ j, Solid (d j) (p j).val}
  zero_mem' := fun j => ⟨isHomogeneous_zero _ _ _,by simp⟩
  add_mem' := fun h h' j => (h j).plus (h' j)
  smul_mem' := by
    intro t x hx j
    change Solid (d j) (t • (x j).val)
    rw [smul_eq_C_mul]
    exact (hx j).scale _

def incidence (d : J → ℕ) (z : ι → ℂ) : complexForms ι d →ₗ[ℂ] (J → ℂ) where
  toFun p j := atPoint (d j) z (p.val j)
  map_add' x y := by funext j;exact map_add (atPoint (d j) z) _ _
  map_smul' t x := by funext j;exact map_smul (atPoint (d j) z) t _

theorem incidence_surjective (d : J → ℕ) (hz : z ≠ 0) :
    Function.Surjective (incidence d z) := by
  choose p hp he using fun j => no_base_point hz (d j)
  intro x
  let a j := x j / eval z (p j)
  let v : complexForms ι d := ⟨fun j => ⟨C (a j)*p j,(hp j).1.C_mul _⟩,
    fun j => (hp j).scale (a j)⟩
  refine ⟨v,?_⟩
  funext j
  change atPoint (d j) z (v.val j) = x j
  rw [atPoint_eq]
  change eval z (C (a j)*p j) = x j
  rw [map_mul,eval_C]
  exact div_mul_cancel₀ _ (he j)

/-- Each coefficient slot contributes exactly one condition at a fixed
nonzero projective representative. -/
theorem incidence_codimension [Fintype J] (d : J → ℕ) (hz : z ≠ 0) :
    Fintype.card J + finrank ℂ (LinearMap.ker (incidence d z)) =
      finrank ℂ (complexForms ι d) := by
  have H := LinearMap.finrank_range_add_finrank_ker (K:=ℂ) (V:=complexForms ι d) (V₂:=J → ℂ) (incidence d z)
  rw [LinearMap.range_eq_top.mpr (incidence_surjective d hz),finrank_top,finrank_pi] at H
  exact H

end Extremal.Cx
end
