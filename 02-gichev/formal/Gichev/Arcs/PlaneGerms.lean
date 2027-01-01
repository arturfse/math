module

public import Gichev.Arcs.EuclidWinding

@[expose] public section

noncomputable section
namespace ForgetDB.Harmonics.Signed.Gichev.Germs
open Finset Filter Topology unitInterval Real

def direction (t : ℝ) : ℝ × ℝ := (cos t, sin t)

/-- Taylor data on a plane germ. The leading part is harmonic in the
same coordinates for both functions. The remainder is a C¹ family of
homogeneous terms of degree k+1, evaluated on the diagonal. -/
def Leading (f : ℝ × ℝ → ℝ) (k : ℕ) :=
  ∃ (P : ℝ × ℝ → ℝ) (R : (ℝ × ℝ) × (ℝ × ℝ) → ℝ) (a α : ℝ),
    a ≠ 0 ∧ (∀ t, P (direction t) = a * cos ((k:ℝ)*t - α)) ∧
    (∀ y (r : ℝ), P (r • y) = r^k * P y) ∧
    ContDiff ℝ 1 R ∧
    (∀ x y (r : ℝ), R (x,r • y) = r^(k+1) * R (x,y)) ∧
    ∀ᶠ y in 𝓝 0, f y = P y + R (y,y)

def indexAtZero (f g : ℝ × ℝ → ℝ) (d : ℤ) :=
  ∀ᶠ s in 𝓝[>] (0:ℝ), Winds (fun t : I =>
    let x := s • direction (2*π*t)
    (⟨f x,g x⟩ : ℂ)) d

private theorem blowup {f : ℝ × ℝ → ℝ} {k : ℕ} (h : Leading f k) :
    ∃ F : Signal, Tone F k ∧ ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ t, f (s • direction t) = s^k * F s t := by
  obtain ⟨P,R,a,α,ha,hl,hP,hC,hR,he⟩ := h
  let F : Signal := fun s t => a * cos ((k:ℝ)*t - α) + s * R (s • direction t,direction t)
  obtain ⟨δ,hδ,hd⟩ := Metric.eventually_nhds_iff.mp he
  have he' : ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ t, f (s • direction t) = s^k * F s t := by
    filter_upwards [self_mem_nhdsWithin, (gt_mem_nhds hδ : Set.Iio δ ∈ 𝓝 (0:ℝ))
      |> mem_nhdsWithin_of_mem_nhds] with s hs hsd
    change 0 < s at hs
    change s < δ at hsd
    intro t
    have hu : ‖direction t‖ ≤ 1 := by
      rw [direction,Prod.norm_def]
      exact max_le (abs_cos_le_one _) (abs_sin_le_one _)
    have hv : dist (s • direction t) 0 < δ := by
      rw [dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos hs]
      exact lt_of_le_of_lt (by simpa using mul_le_mul_of_nonneg_left hu hs.le) hsd
    rw [hd hv,hP,hR,hl]
    dsimp [F]
    ring
  refine ⟨F,⟨?_,?_,a,α,ha,?_⟩,he'⟩
  · have hc : ContDiff ℝ 1 direction := by unfold direction;fun_prop
    change ContDiff ℝ 1 (fun z : ℝ × ℝ => F z.1 z.2)
    unfold F
    fun_prop
  · filter_upwards [he',self_mem_nhdsWithin] with s hv hs
    change 0 < s at hs
    apply mul_left_cancel₀ (pow_ne_zero k hs.ne')
    rw [← hv,← hv]
    simp [direction]
  · intro t; simp [F]

private theorem scale_winding {F G : Signal} {k l : ℕ} (hf : Tone F k) (hg : Tone G l)
    {s : ℝ} (hc : tracePair F G s 1 = tracePair F G s 0)
    {d : ℤ} {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hw : Winds (fun t : I => (⟨a * F s (2*π*t), b * G s (2*π*t)⟩ : ℂ)) d) :
    Winds (tracePair F G s) d := by
  refine hw.close (joined_cont (continuous_const.mul (hf.cont s))
    (continuous_const.mul (hg.cont s))) (joined_cont (hf.cont s) (hg.cont s)) ?_ hc ?_
  · exact Complex.ext (congrArg (a * ·) (congrArg Complex.re hc))
      (congrArg (b * ·) (congrArg Complex.im hc))
  intro t
  change 0 < F s (2*π*t)*(a*F s (2*π*t)) + G s (2*π*t)*(b*G s (2*π*t))
  rw [mul_left_comm _ a,mul_left_comm _ b,← sq,← sq]
  by_cases h : F s (2*π*t) = 0
  · have hn : G s (2*π*t) ≠ 0 := by
      intro h'
      exact hw.1 t (Complex.ext (by simp [h]) (by simp [h']))
    exact add_pos_of_nonneg_of_pos (by positivity) (by positivity)
  · exact add_pos_of_pos_of_nonneg (by positivity) (by positivity)

/-- The order bound is local. No global polynomial, PDE, sphere
or equal-eigenvalue hypothesis appears in the statement. -/
theorem local_gcd {f g : ℝ × ℝ → ℝ} {k l : ℕ} (hk : 0 < k) (hl : 0 < l)
    (hf : Leading f k) (hg : Leading g l) {d : ℤ} (h : indexAtZero f g d) :
    d.natAbs ≤ Nat.gcd k l := by
  obtain ⟨F,hF,he⟩ := blowup hf
  obtain ⟨G,hG,he'⟩ := blowup hg
  have hs : ∀ᶠ s in 𝓝[>] (0:ℝ), 0 < s := self_mem_nhdsWithin
  unfold indexAtZero at h
  obtain ⟨s,hpos,hu,hv,hw,hloop,hb⟩ := (hs.and (he.and (he'.and (h.and
    ((hF.loop hG).and (winding_gcd _ _ _ _ hF hG hk hl)))))).exists
  apply hb d
  apply scale_winding hF hG hloop (pow_pos hpos k) (pow_pos hpos l)
  simpa only [hu,hv] using hw

end ForgetDB.Harmonics.Signed.Gichev.Germs
