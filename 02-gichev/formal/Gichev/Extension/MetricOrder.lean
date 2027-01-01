module

public import Gichev.Extension.MetricIndex
public import Gichev.Extension.SurfNormal

@[expose] public section

noncomputable section
namespace ForgetDB.Harmonics.Signed.Gichev.Spectrum
open Filter Topology unitInterval Real
namespace EllipticExample

open Surface InnerProductSpace Laplacian
open scoped ContDiff
lemma orders : HasOrder cubic 3 ∧ HasOrder quintic 5 ∧ HasOrder skew 5 := by
  have B (k : ℕ) (u : Surface.Plane) (nz : u ≠ 0)
      (e : ∀ (r : ℝ) (z : ℂ), u (r • z) = r^k*u z) : HasOrder u k := by
    refine ⟨u,fun z => tendsto_const_nhds.congr' ?_,nz⟩
    filter_upwards [self_mem_nhdsWithin] with r hr
    have H : 0 < r := hr
    simp only [e,mul_div_cancel_left₀ _ (pow_ne_zero _ H.ne')]
  have re (r : ℝ) (z : ℂ) : (r • z).re = r * z.re := Complex.reCLM.map_smul r z
  have im (r : ℝ) (z : ℂ) : (r • z).im = r * z.im := Complex.imCLM.map_smul r z
  refine ⟨B 3 cubic ?_ ?_,B 5 quintic ?_ ?_,B 5 skew ?_ ?_⟩
  · intro h;simpa [cubic] using congrFun h 1
  · intro r z; simp only [cubic,smul_pow,re]
  · intro h
    have H := congrFun h Complex.I
    norm_num [quintic,pow_succ] at H
  · intro r z; simp only [quintic,smul_pow,im,re];ring
  · intro h
    have H := congrFun h Complex.I
    norm_num [skew,stretch,pow_succ] at H
  · intro r z
    have a : stretch (r • z) = r • stretch z := by
      apply Complex.ext <;> simp only [stretch,re,im]; ring
    unfold skew
    rw [a];simp only [smul_pow,im]

lemma cubic_operator (z : ℂ) : (Symbol.mk 1 0 1).apply cubic z = 0 := by
  have H : HarmonicAt cubic z := (analyticAt_id.pow 3).harmonicAt_re
  simpa only [Symbol.apply,one_mul,zero_mul,add_zero,laplacian_second,Pi.zero_apply] using H.2.self_of_nhds

lemma skew_operator (z : ℂ) : (Symbol.mk 1 0 (1/3)).apply skew z = 0 := by
  let c : ℝ := (√3)⁻¹
  have E : skew ∘ triangular 1 0 c = fun z : ℂ => (z^5).im := by
    funext w
    have H : stretch (triangular 1 0 c w) = w := by
      apply Complex.ext
      · simp [stretch,triangular_re]
      rw [stretch,triangular_im]
      dsimp [c];field_simp;ring
    simp [skew,H]
  obtain ⟨x,rfl⟩ := triangular_surj one_pos (show 0 < c by unfold c;positivity) 0 z
  have T : stretch = triangular 1 0 (√3) := by
    funext w; apply Complex.ext <;> simp [stretch,triangular_re,triangular_im,mul_comm]
  have C : ContDiff ℝ ∞ skew := by
    unfold skew
    rw [T]
    exact Complex.imCLM.contDiff.comp ((triangular 1 0 (√3)).contDiff.pow 5)
  have H : HarmonicAt (skew ∘ triangular 1 0 c) x := by
    rw [E]; exact (analyticAt_id.pow 5).harmonicAt_im
  have l := H.2.self_of_nhds
  rw [laplacian_triangular C] at l
  simpa [c,inv_pow,Real.sq_sqrt,one_div] using l

end EllipticExample
end ForgetDB.Harmonics.Signed.Gichev.Spectrum
end
