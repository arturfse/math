module

public import Gichev.Extension.SurfSpectrum
public import Gichev.Extension.GermSign

@[expose] public section

/-!
The explicit separated-ray formula. The identity transition is allowed
when the reference coordinate is already isothermal.
-/

noncomputable section
namespace ForgetDB.Harmonics.Signed.Gichev.Spectrum.Surface.Chart
open Filter Topology Real InnerProductSpace
open scoped ContDiff

variable {S : Type*} [TopologicalSpace S] {o : S} {k l : ℕ} {u v : S → ℝ}
  {D : ℤ} {a b : Chart o} {e : ℂ} {B φ : ℝ}

lemma isothermal_self (r : a.metric.Regular) (m : a.metric.Isothermal) :
    a.IsothermalFor a := by
  have E : a.transition a =ᶠ[𝓝 0] id := by
    filter_upwards [a.param.open_source.mem_nhds a.origin] with z hz
    exact a.param.left_inv hz
  have H : SmoothMap (a.transition a) := by
    filter_upwards [eventually_eventuallyEq_nhds.mpr E] with z h
    exact contDiffAt_id.congr_of_eventuallyEq h
  have d : fderiv ℝ (a.transition a) =ᶠ[𝓝 0] fun _ => ContinuousLinearMap.id ℝ ℂ := by
    filter_upwards [E.fderiv (𝕜 := ℝ)] with z hz
    rw [hz,fderiv_id]
  refine ⟨r,⟨H,H⟩,?_,?_,m⟩
  · rw [jac,d.eq_of_nhds]
    simp [cross]
  filter_upwards [E,d,H] with z e' d' h
  have t := h.differentiableAt (by simp)
  constructor <;>
    simp [Coordinates.a,Coordinates.b,Coordinates.c,Coordinates.d,
      Coordinates.X_first t,Coordinates.Y_first t,e',d']

theorem surface_signed (h : a.IsothermalFor b) (hk : k > 0) (hl : l > 0)
    (n : e ≠ 0) (sep : ¬SharedRay k l 1 e)
    (hb : B > 0) (eq : ∀ x, piece l e (phase x) = B * rot l φ x)
    (d : a.RangeAt b k l 1 e D) :
    let g := k.gcd l
    let j := k/g
    let i := l/g
    (D:ℝ) = if j%2=1 ∧ i%2=1 then -(g:ℝ)*(-1:ℝ)^((j-1)/2)*sgn (cos (j*φ)) else 0 := by
  obtain ⟨U,V,p,q,w⟩ := (surface_range h hk hl one_ne_zero n).mp d
  have distinct : Separate k l e := by
    intro x hx z
    apply sep
    refine ⟨x,?_,z⟩
    simpa [hx] using piece_real x 1 k
  exact separated_sign hk hl distinct p q w hb eq

end ForgetDB.Harmonics.Signed.Gichev.Spectrum.Surface.Chart
end
