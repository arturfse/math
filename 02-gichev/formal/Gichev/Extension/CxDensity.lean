module

public import Gichev.Extension.CxZariski

@[expose] public section

noncomputable section
namespace Extremal.Cx
open MvPolynomial Finset Module Filter Topology ComplexConjugate
open ForgetDB.Harmonics.Signed.Gichev.Higher

variable {ι J κ : Type}

lemma realPoly_idem (p : Poly ι) : realPoly (realPoly p) = realPoly p := by
  have hc : MvPolynomial.map (starRingEnd ℂ) (realPoly p) = realPoly p := by
    have he : (starRingEnd ℂ).comp (starRingEnd ℂ) = RingHom.id ℂ := by ext x;simp
    simp only [realPoly,map_add,map_mul,map_C,map_inv₀,MvPolynomial.map_map,he,
      MvPolynomial.map_id]
    simp [add_comm,show (starRingEnd ℂ) 2 = 2 by
      rw [show (2:ℂ)=1+1 by norm_num,map_add,map_one]]
  rw [realPoly,hc]
  have h : (C ((2:ℂ)⁻¹) : Poly ι) * 2 = 1 := by
    rw [←show (C (2:ℂ) : Poly ι) = 2 by rw [show (2:ℂ) = 1+1 by norm_num,
      map_add,map_one,one_add_one_eq_two],←map_mul,inv_mul_cancel₀ two_ne_zero,map_one]
  linear_combination realPoly p * h

lemma real_smul (t : ℝ) (p : Poly ι) : t • p = C (t:ℂ) * p := by
  rw [←Complex.coe_smul t p,smul_eq_C_mul]

variable [Fintype ι] {d : J → ℕ}

/-- The product of the spaces of harmonic forms with real coefficients.
Each component is stored inside its finite-dimensional degree slice. -/
def forms (ι : Type) [Fintype ι] (d : J → ℕ) :
    Submodule ℝ ((j : J) → H ι (d j)) where
  carrier := {p | ∀ j, Solid (d j) (p j).val ∧ realPoly (p j).val = (p j).val}
  zero_mem' := fun j => ⟨⟨isHomogeneous_zero _ _ _,by simp⟩,by simp [realPoly]⟩
  add_mem' := by
    intro x y hx hy j
    refine ⟨(hx j).1.plus (hy j).1,?_⟩
    change realPoly ((x j).val + (y j).val) = (x j).val + (y j).val
    rw [realPoly_add,(hx j).2,(hy j).2]
  smul_mem' := by
    intro t x hx j
    change Solid (d j) (t • (x j).val) ∧ realPoly (t • (x j).val) = t • (x j).val
    rw [real_smul,realPoly_scale,(hx j).2]
    exact ⟨(hx j).1.scale _,rfl⟩

def component (j : J) : forms ι d →ₗ[ℝ] Poly ι where
  toFun p := (p.val j).val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def realTuple (p : J → Poly ι) (hp : ∀ j, Solid (d j) (p j)) : forms ι d :=
  ⟨fun j => ⟨realPoly (p j),realPoly_hom (hp j).1⟩,fun j =>
    ⟨realPoly_solid (hp j),realPoly_idem _⟩⟩

lemma realTuple_value (p : J → Poly ι) (hp : ∀ j, Solid (d j) (p j)) (j : J) (x : ι → ℝ) :
    val (component j (realTuple p hp)) x = val (p j) x := by
  change (eval _ (realPoly (p j))).re = _
  rw [realPoly_value,Complex.ofReal_re]

def origin (e : Option J ≃ ι) (d : J → ℕ) : forms ι d :=
  realTuple (template e d) (fun _ => pure_wave (e.injective.ne (by simp)) Complex.I_sq _)

variable [Fintype κ]

/-- Affine coordinates centered on a particular harmonic tuple. -/
def coordinates (e : Option J ≃ ι) (b : Basis κ ℝ (forms ι d)) :
    (κ → ℝ) ≃ forms ι d :=
  b.equivFun.symm.toEquiv.trans (Equiv.addLeft (origin e d))

lemma coordinates_apply (e : Option J ≃ ι) (b : Basis κ ℝ (forms ι d)) (t : κ → ℝ) (j : J) :
    component j (coordinates e b t) = realPoly (template e d j) +
      ∑ i, C (t i : ℂ) * component j (b i) := by
  change component j (origin e d + b.equivFun.symm t) = _
  rw [b.equivFun_symm_apply,map_add,map_sum]
  simp only [map_smul,real_smul]
  rfl

def openSet (G : Poly κ) : Set (κ → ℝ) :=
  {t | eval (fun i => (t i : ℂ)) G ≠ 0}

/-- The same determinant works in any real basis of the full product
of harmonic spaces. Its constant coefficient is 1, and its nonvanishing
defines a dense open set of real parameters. -/
theorem harmonic_open (e : Option J ≃ ι) (hd : ∀ j, 0 < d j)
    (b : Basis κ ℝ (forms ι d)) :
    ∃ G : Poly κ, eval 0 G = 1 ∧ Dense (openSet G) ∧ IsOpen (openSet G) ∧
      (∀ t : κ → ℂ, eval t G ≠ 0 →
        Good (e none) (zeroSet (affine (fun j => realPoly (template e d j))
          (fun i j => component j (b i)) t))) ∧
      ∀ t ∈ openSet G, Good (e none) (common (fun j => component j (coordinates e b t))) := by
  have h (i : κ) (j : J) : (component j (b i)).IsHomogeneous (d j) := ((b i).val j).property
  obtain ⟨G,hG,hG'⟩ := zariski_open hd (diagonal_template e d) h
  refine ⟨G,hG,dense_real hG,?_,hG',fun t ht => ?_⟩
  · exact isOpen_ne_fun ((continuous_eval G).comp (continuous_pi
      (fun i => Complex.continuous_ofReal.comp (continuous_apply i)))) continuous_const
  have hr (j) : realPoly (component j (coordinates e b t)) =
      component j (coordinates e b t) := ((coordinates e b t).property j).2
  simp only [common,hr]
  simp only [coordinates_apply]
  exact hG' (fun i => (t i : ℂ)) ht

/-- A concrete choice of coordinates always exists. -/
theorem harmonic_dense [Fintype J] (e : Option J ≃ ι) (hd : ∀ j, 0 < d j) :
    ∃ (m : ℕ) (u : (Fin m → ℝ) ≃ forms ι d) (G : Poly (Fin m)),
      eval 0 G = 1 ∧ Dense (openSet G) ∧ IsOpen (openSet G) ∧
      ∀ t ∈ openSet G, Good (e none) (common (fun j => component j (u t))) := by
  let _ := Module.Free.of_divisionRing ℝ (forms ι d)
  let b := Module.finBasis ℝ (forms ι d)
  obtain ⟨G,hG,hd,ho,_,h⟩ := harmonic_open e hd b
  exact ⟨_,coordinates e b,G,hG,hd,ho,h⟩

end Extremal.Cx
end
