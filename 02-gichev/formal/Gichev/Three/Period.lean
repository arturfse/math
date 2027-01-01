module

public import Gichev.Arcs.EuclidWinding

@[expose] public section

noncomputable section
namespace ForgetDB.Harmonics.Signed.Gichev.Spectrum
open Finset Filter Topology unitInterval Real

def rot (k : ℕ) (u : ℝ) (t : ℝ) := cos ((k:ℝ)*t-u)
def sn (k : ℕ) (t : ℝ) := sin ((k:ℝ)*t)
def w (F G : ℝ → ℝ) (t : I) := (⟨F (2*π*t),G (2*π*t)⟩ : ℂ)

lemma increment {f : I → ℂ} {n : ℕ} {d : ℤ} (γ : Boundary) (hn : 0 < n)
    (hf : Winds f d) (rep : ∀ (j : ℕ), j < n → ∀ t s : I,
      (s:ℝ) = ((j:ℝ)+t)/n → f s = γ.path t) : d = n*γ.degree := by
  obtain ⟨_,a,ha,hd,harg⟩ := hf
  have E (j : ℕ) (hj : j ≤ n) : ∀ t : I, (t:ℝ) = j/(n:ℝ) →
       a t-a 0 = (j:ℝ)*(γ.degree*(2*π)) := by
    induction j with
    | zero =>
      intro t ht
      rw [show t = 0 by ext;simpa using ht]
      simp
    | succ j ih =>
      intro t ht
      have npos : (0:ℝ) < n := by exact_mod_cast hn
      let S : I → I := fun u => ⟨((j:ℝ)+u)/n,by
        constructor
        · exact div_nonneg (add_nonneg (Nat.cast_nonneg _) u.2.1) npos.le
        · rw [div_le_iff₀ npos,one_mul]
          exact (add_le_add_right u.2.2 _).trans (by exact_mod_cast hj)⟩
      have hs : Continuous S := by unfold S;fun_prop
      have hA (u) : (a (S u) : Angle) = ((γ.path u).arg : Angle) := by
        rw [harg,rep j hj u (S u) rfl]
      obtain ⟨b,hb⟩ := Angle.angle_eq_iff_two_pi_dvd_sub.mp (show
        (a (S 1) : Angle) = a (S 0) by rw [hA,γ.closes,hA])
      rw [mul_comm] at hb
      have hw : Winds γ.path b := ⟨γ.avoids, a ∘ S,ha.comp hs,hb,hA⟩
      have I0 := ih (by omega) (S 0) (by simp [S])
      rw [hw.eq_degree γ] at I0 ⊢
      rw [show t = S 1 by ext;simpa [S] using ht,Nat.cast_succ]
      linear_combination I0 + hb
  have h := E n le_rfl 1 (by simp [div_self (by positivity : (n:ℝ) ≠ 0)])
  rw [hd,←mul_assoc (n:ℝ)] at h
  exact_mod_cast mul_right_cancel₀ Real.two_pi_pos.ne' h

lemma rot_tone (k : ℕ) (u : ℝ) : Tone (fun _ => rot k u) k := by
  refine ⟨?_,Eventually.of_forall (fun _ => ?_),1,u,one_ne_zero,fun t => (one_mul _).symm⟩
  · unfold Function.uncurry rot;fun_prop
  · simp [rot,cos_nat_mul_two_pi_sub]

lemma sn_tone (k : ℕ) : Tone (fun _ => sn k) k := by
  have e : sn k = rot k (π/2) := by
    funext t; simp [sn,rot,cos_sub]
  rw [e];exact rot_tone _ _

lemma turns {k p : ℕ} {u : ℝ} {D : ℤ} (hk : 0 < k) (hp : 0 < p)
    (hw : Winds (w (sn k) (rot p u)) D) :
    D = 0 ∨ D.natAbs = k.gcd p := by
  obtain ⟨s,hs⟩ := (winding_gcd _ _ _ _ (sn_tone k) (rot_tone p u) hk hp).exists
  have le := hs D hw
  let g := k.gcd p
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ hk
  obtain ⟨a,ha⟩ := Nat.gcd_dvd_left k p
  obtain ⟨b,hb⟩ := Nat.gcd_dvd_right k p
  change k = g*a at ha
  change p = g*b at hb
  have rep (j : ℕ) (t s : I) (h : (s:ℝ) = ((j:ℝ)+t)/g) :
      w (sn k) (rot p u) s = w (sn a) (rot b u) t := by
    have hg' : (g:ℝ) ≠ 0 := by positivity
    unfold w sn rot
    rw [ha,hb,h, show (↑(g*a):ℝ)*(2*π*((j+t)/g)) = a*(2*π*t)+↑(a*j)*(2*π) by
      push_cast;field_simp;ring,
      show (↑(g*b):ℝ)*(2*π*((j+t)/g))-u = (b*(2*π*t)-u)+↑(b*j)*(2*π) by
        push_cast;field_simp;ring,sin_add_nat_mul_two_pi,cos_add_nat_mul_two_pi]
  have nz (t : I) : w (sn a) (rot b u) t ≠ 0 := by
    have hh : (1:ℝ) ≤ g := by exact_mod_cast hg
    let s : I := ⟨(t:ℝ)/g,by
      constructor
      · exact div_nonneg t.2.1 (Nat.cast_nonneg _)
      rw [div_le_iff₀ (by positivity : (0:ℝ)<g),one_mul]
      exact t.2.2.trans hh⟩
    rw [←rep 0 t s (by simp [s])]
    exact hw.1 _
  let γ : Boundary := ⟨⟨w (sn a) (rot b u),joined_cont (by unfold sn;fun_prop)
    (by unfold rot;fun_prop)⟩,by
      change w (sn a) (rot b u) 1 = w (sn a) (rot b u) 0
      simp [w,sn,rot,cos_nat_mul_two_pi_sub,show sin ((a:ℝ)*(2*π))=0 by
        simpa using Real.sin_add_nat_mul_two_pi 0 a],nz⟩
  have e := increment γ hg hw (fun j _ => rep j)
  by_cases HD : D = 0
  · exact Or.inl HD
  right
  apply le_antisymm le
  have dd : g ∣ D.natAbs := by rw [e,Int.natAbs_mul,Int.natAbs_natCast];exact dvd_mul_right _ _
  exact Nat.le_of_dvd (Int.natAbs_pos.mpr HD) dd
end ForgetDB.Harmonics.Signed.Gichev.Spectrum
