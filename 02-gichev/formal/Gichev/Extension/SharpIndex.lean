module

public import Gichev.Extension.SharpBand

@[expose] public section

noncomputable section
namespace ForgetDB.Harmonics.Signed.Gichev.Spectrum
open Finset Filter Topology unitInterval Real
namespace AngularMode
open MvPolynomial Angular.Cartesian
open Angular (Coeff mode wave q base base_endpoint radialPart)
open scoped ContDiff
variable {k l n i : ℕ} {D : ℤ} {B : ℝ} {M : Data} {x r : ℝ}

private theorem winds_diag (F G : I → ℝ) (cf : Continuous F) (cg : Continuous G)
    (lf : F 1 = F 0) (lg : G 1 = G 0) {d : ℤ}
    (hw : Winds (fun t => (⟨F t,G t⟩ : ℂ)) d) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Winds (fun t => (⟨a * F t,b * G t⟩ : ℂ)) d := by
  refine hw.close (joined_cont cf cg)
    (joined_cont (continuous_const.mul cf) (continuous_const.mul cg))
    (by rw [lf,lg]) (by rw [lf,lg]) ?_
  intro t
  change 0 < a * F t * F t + b * G t * G t
  rw [mul_assoc,mul_assoc b,← sq,← sq]
  by_cases h : F t = 0
  · have hn : G t ≠ 0 := fun h' => hw.1 t (Complex.ext h h')
    exact add_pos_of_nonneg_of_pos (by positivity) (by positivity)
  · exact add_pos_of_pos_of_nonneg (by positivity) (by positivity)


private theorem on_turn (k : ℕ) : sin (k*(2*π)) = 0 := by
  simpa using sin_add_nat_mul_two_pi 0 k

lemma sparse_index (hk : k > 0) (hl : 0 < l) (h : Band l M) (a : Initial M l 1) :
    let N := (2*l+1)*k
    Index k (series N (extend N M)) (-(Nat.gcd k l:ℤ)) := by
  intro N
  have hm : l < N := by unfold N; nlinarith
  filter_upwards [self_mem_nhdsWithin,rad_positive N l,
    (weight_small hm).eventually (sharp_loop k l l hk hl)] with s hsin hlj hw
  let e := rad N N s / rad N l s
  let F (t : I) := sin (k*(2*π*t))
  let G (t : I) := sin (l*(2*π*t)) + e*cos (N*(2*π*t))
  have ew : rad N l s * e = rad N N s := mul_div_cancel₀ _ hlj.ne'
  have he : w (fun x => s^k * sn k x) (series N (extend N M) s) =
      fun t : I => (⟨s^k * F t,rad N l s * G t⟩ : ℂ) := by
    funext t
    apply Complex.ext
    · rfl
    · change series N (extend N M) s (2*π*t) = rad N l s * G t
      unfold G
      rw [sparse_value hl hm h a,mul_add,← mul_assoc (rad N l s) e,ew]
      simp only [sn,rot,sub_zero]
  rw [he]
  refine winds_diag F G (by unfold F; fun_prop) (by unfold G; fun_prop) ?_ ?_ hw
    (pow_pos (show 0 < s from hsin) k) hlj
  · simp [F,on_turn]
  · simp [G,on_turn,cos_nat_mul_two_pi]

end AngularMode
end ForgetDB.Harmonics.Signed.Gichev.Spectrum
end
