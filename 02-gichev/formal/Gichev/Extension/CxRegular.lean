module

public import Gichev.Extension.CxHigher

@[expose] public section

noncomputable section
namespace Extremal.Cx
open MvPolynomial Finset Filter Topology
open ForgetDB.Harmonics.Signed.Gichev.Higher
open SplitRoots.Joint (one_branch)

variable {ι J : Type} [Fintype ι] {p : J → Poly ι} {d : J → ℕ} {n : ℕ}

lemma finite_transverse (e : Option J ≃ ι) (h : ∀ x, Roots p x → Simple p x) :
    {x | Roots p x}.Finite := by
  let f := vary p e (fun _ => 1)
  have he : f 0 = p := vary_zero _ _ _
  have hs : ContDiff ℝ 1 (eqns e f) := eqns_smooth ..
  have hr (x : ι → ℝ) : eqns e f (0,x) = 0 ↔ Roots p x := by rw [root_eq];simp [he]
  have hc : IsClosed {x | Roots p x} := by
    have H : Continuous (fun x => eqns e f (0,x)) :=
      hs.continuous.comp (continuous_const.prodMk continuous_id)
    have h' := isClosed_eq H (continuous_const (y := (0 : ι → ℝ)))
    simp only [hr] at h'
    exact h'
  have K : IsCompact {x | Roots p x} :=
    isCompact_Icc.of_isClosed_subset hc (fun _ hx => on_box hx.1)
  apply K.finite
  apply IsDiscrete.of_nhdsWithin
  intro x hx
  have hu : Simple (f 0) x := he.symm ▸ h x hx
  obtain ⟨φ,_,hφ⟩ := one_branch hs ((hr _).mpr hx) ((invertible_iff hs _).mpr hu)
  have hy : φ 0 = x := hφ.self_of_nhds.1.mp ((hr _).mpr hx)
  have ht : Tendsto (fun y => ((0:ℝ),y)) (𝓝 x) (𝓝 (0,x)) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  rw [le_pure_iff]
  filter_upwards [(ht.eventually hφ).filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with y H H'
  exact (H.1.mp ((hr _).mpr H')).symm.trans hy

lemma exact_iff : Exact n p ↔ {x | Roots p x}.Finite ∧ {x | Roots p x}.ncard = n ∧
    ∀ x, Roots p x → Simple p x := by
  classical
  constructor
  · rintro ⟨S,hc,he,hr⟩
    have H : {x | Roots p x} = S := Set.ext (fun x => (he x).symm)
    refine ⟨H.symm ▸ S.finite_toSet,?_,fun x hx => hr x ((he x).mpr hx)⟩
    rw [H,Set.ncard_coe_finset,hc]
  rintro ⟨hf,hc,hr⟩
  rw [Set.ncard_eq_toFinset_card _ hf] at hc
  exact ⟨_,hc,fun _ => hf.mem_toFinset,fun x hx => hr x (hf.mem_toFinset.mp hx)⟩

/-- No finiteness assumption is needed on the real roots. The original
system can have any positive degrees, including mixed degrees. -/
theorem regular_perturbation [Fintype J] (e : Option J ≃ ι) (hd : ∀ j, 0 < d j)
    (hp : ∀ j, Solid (d j) (p j)) (hs : ∀ x, Roots p x → Simple p x) :
    {x | Roots p x}.Finite ∧
    ∀ᶠ t in 𝓝[≠] (0:ℝ),
      let q := vary p e d t
      (∀ j, Solid (d j) (q j)) ∧ (quadric q).Finite ∧
      LinearIndependent ℝ (fun j => restrict (q j)) ∧
      {x | Roots q x}.Finite ∧ {x | Roots q x}.ncard = {x | Roots p x}.ncard ∧
      ∀ x, Roots q x → Simple q x := by
  have hf := finite_transverse e hs
  have h := transverse_perturbation e hd hp (exact_iff.mpr ⟨hf,rfl,hs⟩)
  refine ⟨hf,?_⟩
  filter_upwards [h] with t ht
  exact ⟨ht.1,ht.2.2.2.2.2,ht.2.2.1,exact_iff.mp ht.2.1⟩

end Extremal.Cx
end
