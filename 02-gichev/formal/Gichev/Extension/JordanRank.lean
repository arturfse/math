module

public import Gichev.Final.ArticleFinal

@[expose] public section

noncomputable section
namespace ForgetDB.Harmonics.Signed.Gichev.Jordan
open LinearMap Module
variable {V : Type*} [AddCommGroup V] [Module ℝ V]
  (T : Module.End ℝ V)

/-- Intrinsic version of the last halves of nilpotent Jordan chains. -/
def tailSpace := ⨆ j : ℕ, LinearMap.range (T^j) ⊓ LinearMap.ker (T^j)

lemma next_range (i : ℕ) : LinearMap.range (T^(i+1)) ≤ LinearMap.range (T^i) := by
  rintro _ ⟨x,rfl⟩
  rw [pow_succ]
  exact ⟨T x,rfl⟩

lemma le_kernel {i j : ℕ} (h : i ≤ j) :
    LinearMap.ker (T^i) ≤ LinearMap.ker (T^j) := by
  intro x hx
  obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [add_comm,pow_add,mem_ker]
  change (T^b) ((T^i) x) = 0
  rw [mem_ker.mp hx,map_zero]

variable [FiniteDimensional ℝ V]

lemma rank_inter (i j : ℕ) :
    finrank ℝ (LinearMap.range (T^(i+j))) +
    finrank ℝ (LinearMap.range (T^i) ⊓ LinearMap.ker (T^j) : Submodule ℝ V) =
    finrank ℝ (LinearMap.range (T^i)) := by
  let W := LinearMap.range (T^i)
  let A := T^j
  have E : (ker (A.domRestrict W)).map W.subtype = W ⊓ ker A := by
    ext x; constructor
    · rintro ⟨y,h,rfl⟩
      exact ⟨y.2,mem_ker.mp h⟩
    · intro h; exact ⟨⟨x,h.1⟩,h.2,rfl⟩
  have h := finrank_range_add_finrank_ker (A.domRestrict W)
  rw [range_domRestrict,← Submodule.finrank_map_subtype_eq W, E] at h
  rw [add_comm i j,pow_add]
  change finrank ℝ (LinearMap.range (A.comp (T^i))) + _ = _
  rw [range_comp]
  exact h

lemma rank_drop (i : ℕ) :
    2 * finrank ℝ (LinearMap.range (T^(i+1))) ≤
      finrank ℝ (LinearMap.range (T^i)) + finrank ℝ (LinearMap.range (T^(i+1+1))) := by
  have s := Submodule.finrank_mono (inf_le_inf (next_range T i)
    (le_refl (LinearMap.ker (T^1))))
  have e := rank_inter T i 1
  have f := rank_inter T (i+1) 1
  omega

end ForgetDB.Harmonics.Signed.Gichev.Jordan
end
