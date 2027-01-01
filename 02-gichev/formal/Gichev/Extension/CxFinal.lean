module

public import Gichev.Extension.CxTable
public import Gichev.Extension.CxRegular
public import Gichev.Extension.CxIncidence

@[expose] public section

noncomputable section
namespace Extremal.Cx
open MvPolynomial Finset Module
open ForgetDB.Harmonics.Signed.Gichev.Higher

variable {ι J κ : Type} [Fintype ι] {d : J → ℕ}

def complexComponent (j : J) : complexForms ι d →ₗ[ℂ] Poly ι where
  toFun p := (p.val j).val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def complexOrigin (e : Option J ≃ ι) (d : J → ℕ) : complexForms ι d :=
  ⟨(origin e d).val,fun j => ((origin e d).property j).1⟩

def complexCoordinates [Fintype κ] (e : Option J ≃ ι)
    (b : Basis κ ℂ (complexForms ι d)) : (κ → ℂ) ≃ complexForms ι d :=
  b.equivFun.symm.toEquiv.trans (Equiv.addLeft (complexOrigin e d))

/-- A nonempty principal open subset in any complex basis of the full
parameter space, with the origin translated to our explicit example. -/
theorem complex_open [Fintype κ] (e : Option J ≃ ι) (hd : ∀ j, 0 < d j)
    (b : Basis κ ℂ (complexForms ι d)) :
    ∃ G : Poly κ, eval 0 G = 1 ∧ ∀ t : κ → ℂ, eval t G ≠ 0 →
      Good (e none) (zeroSet (fun j => complexComponent j (complexCoordinates e b t))) := by
  have h (i : κ) (j : J) : (complexComponent j (b i)).IsHomogeneous (d j) :=
    ((b i).val j).property
  obtain ⟨G,hG,hG'⟩ := zariski_open hd (diagonal_template e d) h
  refine ⟨G,hG,fun t ht => ?_⟩
  have he : (fun j => complexComponent j (complexCoordinates e b t)) =
      affine (fun j => realPoly (template e d j)) (fun i j => complexComponent j (b i)) t := by
    funext j
    change complexComponent j (complexOrigin e d + b.equivFun.symm t) = _
    rw [b.equivFun_symm_apply,map_add,map_sum]
    simp only [map_smul,smul_eq_C_mul]
    rfl
  rw [he]
  exact hG' t ht

end Extremal.Cx
end
