module

public import Gichev.Extension.SingleMode

@[expose] public section

noncomputable section
namespace ForgetDB.Harmonics.Signed.Gichev.Spectrum
open Finset Filter Topology unitInterval Real
namespace AngularMode
open MvPolynomial Angular.Cartesian
open Angular (Coeff mode wave q base base_endpoint radialPart)
open scoped ContDiff
variable {k l n i : ℕ} {D : ℤ} {B : ℝ} {M : Data} {x r : ℝ}

lemma sparse_value (hl : 0 < l) (ln : l < n) (h : Band l M) (a : Initial M l 1)
    (s t : ℝ) : series n (extend n M) s t =
      rad n l s * sn l t + rad n n s * rot n 0 t := by
  let i : Fin n := ⟨l-1, by omega⟩
  let j : Fin n := ⟨n-1, by omega⟩
  have hi : i.val+1=l := Nat.sub_add_cancel hl
  have hj : j.val+1=n := Nat.sub_add_cancel (by omega)
  have ij : i ≠ j := by omega
  unfold series
  rw [← sum_subset (subset_univ ({i,j} : Finset (Fin n))) ?_,sum_pair ij]
  · simp [hi,hj,extend,ln.ne,a.2,norm_one]
  intro b _ nb
  simp at nb
  have u : b.val+1 ≠ n := by omega
  have e : M (b.val+1) t = 0 := by
    rcases lt_or_gt_of_ne (show b.val+1 ≠ l by omega) with e | e
    · exact a.1 _ e t
    · exact h.stop _ e t
  simp [extend,u,e]

lemma weight_small (ln : l < n) :
    Tendsto (fun s => rad n n s / rad n l s) (𝓝[>] (0:ℝ)) (𝓝[>] (0:ℝ)) := by
  have h := (mode_limit n 1 ln.le).div (rad_ratio n l) one_ne_zero
  simp only [ite_eq_right ln.ne',zero_div,mul_one] at h
  refine tendsto_nhdsWithin_iff.mpr ⟨h.congr' ?_,?_⟩
  · filter_upwards [self_mem_nhdsWithin] with s h
    exact div_div_div_cancel_right₀ (pow_pos (show 0 < s from h) l).ne' _ _
  filter_upwards [rad_positive n n,rad_positive n l] with s a b
  exact div_pos a b

end AngularMode
end ForgetDB.Harmonics.Signed.Gichev.Spectrum
end
