module

public import Gichev.Extension.SharpIndex

@[expose] public section

noncomputable section
namespace ForgetDB.Harmonics.Signed.Gichev.Spectrum
open Finset Filter Topology unitInterval Real
namespace AngularMode
open MvPolynomial Angular.Cartesian
open Angular (Coeff mode wave q base base_endpoint radialPart)
open scoped ContDiff
variable {k l n i : ℕ} {D : ℤ} {B : ℝ} {M : Data} {x r : ℝ}

/-- The actual two-mode example, including finiteness away from the pole. -/
theorem sharp_finite (k l : ℕ) (hk : k > 0) (hl : 0 < l) :
    let N := (2*l+1)*k
    ∃ f g : Form, Harmonic N f ∧ Harmonic N g ∧ onChart f 0 = 0 ∧ onChart g 0 = 0 ∧
      Single N k f ∧
      (∀ s t, eval (polarPoint s t) g =
        rad N l s * sn l t + rad N N s * cos (N*t)) ∧
      Lead k f 1 ∧ Lead l g 1 ∧ Degree f g (-(Nat.gcd k l:ℤ)) ∧
      (Conic.zeroSet f g).Finite := by
  intro N
  have hn : k < N := by unfold N; nlinarith
  have hm : l < N := by unfold N; nlinarith
  obtain ⟨M,h,a⟩ := simple_data hl 1
  obtain ⟨f,hf,zf,u⟩ := one_form N k hk hn.le
  have b := extend_band h hm
  obtain ⟨g,hg,zg,v⟩ := exists_form b
  have hw := sparse_index hk hl h a
  refine ⟨f,g,hf,hg,zf,zg,u,?_,?_,(initial_iff b v hl hm.le).mpr (extend_initial a hm),
    (transport b u v).mpr hw,finite_global (by omega) hk u v b (top_active _ _) hw⟩
  · intro s t
    rw [v,sparse_value hl hm h a,rot,sub_zero]
  · intro t
    unfold Single at u
    simp_rw [u,norm_one]
    simpa only [one_mul,div_mul_eq_mul_div] using (rad_ratio N k).mul_const (sn k t)


end AngularMode
end ForgetDB.Harmonics.Signed.Gichev.Spectrum
end
