module

public import Gichev.Extension.JordanRank

@[expose] public section

noncomputable section
namespace ForgetDB.Harmonics.Signed.Gichev.Jordan
open LinearMap Module
variable {V : Type*} [AddCommGroup V] [Module ℝ V]
  (T : Module.End ℝ V)

def level (i : ℕ) := tailSpace T ⊓ LinearMap.ker (T^i)

variable [FiniteDimensional ℝ V]

lemma tail_step (i : ℕ) :
    finrank ℝ (level T i) + finrank ℝ (LinearMap.range (T^(i+1+i))) ≤
      finrank ℝ (level T (i+1)) + finrank ℝ (LinearMap.range (T^(i+1+(i+1)))) := by
  let W := LinearMap.range (T^(i+1)) ⊓ LinearMap.ker (T^(i+1))
  have a : level T i ⊔ W ≤ level T (i+1) := by
    refine sup_le (inf_le_inf le_rfl (le_kernel T (Nat.le_succ i))) ?_
    exact le_inf (le_iSup (fun j : ℕ => LinearMap.range (T^j) ⊓ LinearMap.ker (T^j)) (i+1)) inf_le_right
  have b : level T i ⊓ W ≤ LinearMap.range (T^(i+1)) ⊓ LinearMap.ker (T^i) :=
    le_inf (inf_le_right.trans inf_le_left) (inf_le_left.trans inf_le_right)
  have f := Submodule.finrank_sup_add_finrank_inf_eq (level T i) W
  have g := Submodule.finrank_mono a
  have h := Submodule.finrank_mono b
  have u := rank_inter T (i+1) i
  have v := rank_inter T (i+1) (i+1)
  unfold W at f g h
  omega

lemma accumulated (i : ℕ) :
    finrank ℝ (LinearMap.range T) ≤
      2 * finrank ℝ (level T i) + finrank ℝ (LinearMap.range (T^(2*i+1))) := by
  induction i with
  | zero =>
    rw [show 2*0+1=1 by rfl,pow_one]
    exact Nat.le_add_left _ _
  | succ i ih =>
    have u := tail_step T i
    rw [show i+1+i=2*i+1 by omega, show i+1+(i+1)=2*i+1+1 by omega] at u
    have d := rank_drop T (2*i+1)
    rw [show 2*(i+1)+1=2*i+1+1+1 by omega]
    omega

theorem half_rank (nil : IsNilpotent T) :
    finrank ℝ (LinearMap.range T) ≤ 2 * finrank ℝ (tailSpace T) := by
  obtain ⟨i,hi⟩ := nil
  have z : T^(2*i+1) = 0 := by
    rw [show 2*i+1=i+(i+1) by omega,pow_add,hi,zero_mul]
  have h := accumulated T i
  rw [z,LinearMap.range_zero] at h
  have e : finrank ℝ (level T i) ≤ finrank ℝ (tailSpace T) :=
    Submodule.finrank_mono inf_le_left
  simp at h
  omega

end ForgetDB.Harmonics.Signed.Gichev.Jordan
end
