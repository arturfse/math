module

public import EulerSphere.Diagonalize
public import EulerSphere.Counterexample

@[expose] public section

/-!
# Equal invariants imply congruence by a symmetry of the polar axis
-/

open MeasureTheory Real

noncomputable section
namespace EulerSphere

theorem PolarCongruent.refl (f : Sphere → ℝ) : PolarCongruent f f :=
  ⟨LinearIsometryEquiv.refl ℝ Space, rfl, fun _ => rfl⟩

theorem PolarCongruent.symm {f g : Sphere → ℝ} (h : PolarCongruent f g) : PolarCongruent g f := by
  obtain ⟨L, hn, hL⟩ := h
  refine ⟨L.symm, ?_, fun x => ?_⟩
  · rw [LinearIsometryEquiv.symm_apply_eq]; exact hn.symm
  · rw [hL]
    congr 1
    exact Subtype.ext (L.apply_symm_apply x.val).symm

theorem PolarCongruent.trans {f g h : Sphere → ℝ} (h1 : PolarCongruent f g)
    (h2 : PolarCongruent g h) : PolarCongruent f h := by
  obtain ⟨L, hn, hL⟩ := h1
  obtain ⟨K, kn, hK⟩ := h2
  refine ⟨K.trans L, ?_, fun x => ?_⟩
  · change L (K north) = north; rw [kn, hn]
  · rw [hK, hL]; rfl

theorem PolarCongruent.rearrangement {f g : Sphere → ℝ} (hf : Continuous f)
    (h : PolarCongruent f g) : Rearrangement f g := by
  obtain ⟨L, _, hL⟩ := h
  have hg : g = fun x => f (move L x) := funext hL
  subst hg
  apply rearrangement_of_moments hf (hf.comp (move_continuous L))
  intro n
  exact (integral_move L (f := fun u => f u ^ n) (hf.pow n)).symm

/-- Rotation of a harmonic about the polar axis by the angle `t`. -/
def turn (t : ℝ) (Y : Coeffs) : Coeffs where
  a := Y.a
  b := cos t * Y.b - sin t * Y.c
  c := cos t * Y.c + sin t * Y.b
  d := (cos t ^ 2 - sin t ^ 2) * Y.d - 2 * cos t * sin t * Y.e
  e := (cos t ^ 2 - sin t ^ 2) * Y.e + 2 * cos t * sin t * Y.d

/-- Reflection of a harmonic in a meridian plane. -/
def reflect (Y : Coeffs) : Coeffs := ⟨Y.a, Y.b, -Y.c, Y.d, -Y.e⟩

theorem turn_congruent (α t : ℝ) (Y : Coeffs) :
    PolarCongruent (wave α Y) (wave α (turn t Y)) := by
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  refine ⟨rotation h01 t, ?_, fun x => ?_⟩
  · ext i
    change spin 0 1 t north i = north i
    fin_cases i <;> simp [spin, north]
  · have c0 : (move (rotation h01 t) x).val 0 = cos t * x.val 0 + sin t * x.val 1 := by
      change spin 0 1 t x.val 0 = _; simp [spin]
    have c1 : (move (rotation h01 t) x).val 1 = cos t * x.val 1 - sin t * x.val 0 := by
      change spin 0 1 t x.val 1 = _; simp [spin]
    have c2 : (move (rotation h01 t) x).val 2 = x.val 2 := by
      change spin 0 1 t x.val 2 = _; simp [spin]
    simp only [wave, harmonic, turn, c0, c1, c2]
    ring

theorem reflect_congruent (α : ℝ) (Y : Coeffs) :
    PolarCongruent (wave α Y) (wave α (reflect Y)) := by
  refine ⟨flip 1, ?_, fun x => ?_⟩
  · ext i
    rw [flip_apply]
    fin_cases i <;> simp [north]
  · simp only [wave, harmonic, reflect, flip_coord]
    simp

/-- Every pair `(u, v)` can be rotated to `(√(u² + v²), 0)`. -/
theorem exists_angle (u v : ℝ) : ∃ t, cos t * u - sin t * v = √(u ^ 2 + v ^ 2) ∧
    cos t * v + sin t * u = 0 := by
  set ρ := √(u ^ 2 + v ^ 2) with hρ
  have h2 : ρ ^ 2 = u ^ 2 + v ^ 2 := Real.sq_sqrt (by positivity)
  by_cases h0 : ρ = 0
  · have hu : u = 0 := by nlinarith [sq_nonneg u, sq_nonneg v, h2, h0]
    have hv : v = 0 := by nlinarith [sq_nonneg u, sq_nonneg v, h2, h0]
    exact ⟨0, by simp [hu, h0], by simp [hv]⟩
  · have hc : (u / ρ) ^ 2 + (-v / ρ) ^ 2 = 1 := by
      field_simp; linarith
    obtain ⟨t, ht1, ht2⟩ : ∃ t, cos t = u / ρ ∧ sin t = -v / ρ := by
      let z : ℂ := ⟨u / ρ, -v / ρ⟩
      have hz : ‖z‖ = 1 := by
        rw [Complex.norm_def, Complex.normSq_apply]
        change √(u / ρ * (u / ρ) + -v / ρ * (-v / ρ)) = 1
        rw [Real.sqrt_eq_one]; linarith
      refine ⟨Complex.arg z, ?_, ?_⟩
      · have := Complex.norm_mul_cos_arg z; rw [hz, one_mul] at this; exact this
      · have := Complex.norm_mul_sin_arg z; rw [hz, one_mul] at this; exact this
    refine ⟨t, ?_, ?_⟩
    · rw [ht1, ht2]; field_simp; linarith
    · rw [ht1, ht2]; field_simp; ring

/-- The invariants in the coordinates of the paper. -/
def invG (Y : Coeffs) : ℝ := Y.b ^ 2 + Y.c ^ 2
def invH (Y : Coeffs) : ℝ := Y.d ^ 2 + Y.e ^ 2
def invK (Y : Coeffs) : ℝ := Y.d * (Y.b ^ 2 - Y.c ^ 2) + 2 * Y.b * Y.c * Y.e

theorem turn_inv (t : ℝ) (Y : Coeffs) : (turn t Y).a = Y.a ∧ invG (turn t Y) = invG Y ∧
    invH (turn t Y) = invH Y ∧ invK (turn t Y) = invK Y := by
  have h := sin_sq_add_cos_sq t
  have hc : cos t ^ 2 = 1 - sin t ^ 2 := by linarith
  refine ⟨rfl, ?_, ?_, ?_⟩
  · simp only [invG, turn]; linear_combination (Y.b ^ 2 + Y.c ^ 2) * h
  · simp only [invH, turn]
    linear_combination (Y.d ^ 2 + Y.e ^ 2) * (sin t ^ 2 + cos t ^ 2 + 1) * h
  · simp only [invK, turn]
    linear_combination (Y.d * (Y.b ^ 2 - Y.c ^ 2) + 2 * Y.b * Y.c * Y.e) *
      (sin t ^ 2 + cos t ^ 2 + 1) * h

theorem reflect_inv (Y : Coeffs) : (reflect Y).a = Y.a ∧ invG (reflect Y) = invG Y ∧
    invH (reflect Y) = invH Y ∧ invK (reflect Y) = invK Y := by
  refine ⟨rfl, ?_, ?_, ?_⟩ <;> simp only [invG, invH, invK, reflect] <;> ring

/-- Normal form: `c = 0`, `b ≥ 0`, `e ≥ 0`, and `e = 0 ≤ d` when `b = 0`. -/
theorem exists_normal (α : ℝ) (Y : Coeffs) : ∃ N : Coeffs,
    PolarCongruent (wave α Y) (wave α N) ∧ N.c = 0 ∧ 0 ≤ N.b ∧ 0 ≤ N.e ∧
      (N.b = 0 → N.e = 0 ∧ 0 ≤ N.d) ∧
      N.a = Y.a ∧ invG N = invG Y ∧ invH N = invH Y ∧ invK N = invK Y := by
  by_cases hg : Y.b = 0 ∧ Y.c = 0
  · obtain ⟨t, h1, h2⟩ := exists_angle Y.d Y.e
    obtain ⟨i1, i2, i3, i4⟩ := turn_inv (t / 2) Y
    have hcos : cos t = cos (t / 2) ^ 2 - sin (t / 2) ^ 2 := by
      have := cos_two_mul' (t / 2); rwa [mul_div_cancel₀ t two_ne_zero] at this
    have hsin : sin t = 2 * cos (t / 2) * sin (t / 2) := by
      have := sin_two_mul (t / 2); rw [mul_div_cancel₀ t two_ne_zero] at this; linarith
    have hd : (turn (t / 2) Y).d = √(Y.d ^ 2 + Y.e ^ 2) := by
      rw [← h1, hcos, hsin]; rfl
    have he : (turn (t / 2) Y).e = 0 := by
      rw [← h2, hcos, hsin]; rfl
    refine ⟨turn (t / 2) Y, turn_congruent _ _ _, ?_, ?_, he.ge, ?_, i1, i2, i3, i4⟩
    · simp [turn, hg.1, hg.2]
    · simp [turn, hg.1, hg.2]
    · intro _; exact ⟨he, by rw [hd]; positivity⟩
  · obtain ⟨t, h1, h2⟩ := exists_angle Y.b Y.c
    obtain ⟨i1, i2, i3, i4⟩ := turn_inv t Y
    have hb : (turn t Y).b = √(Y.b ^ 2 + Y.c ^ 2) := h1
    have hc : (turn t Y).c = 0 := h2
    have hpos : 0 < (turn t Y).b := by
      rw [hb]; apply Real.sqrt_pos.mpr
      rcases not_and_or.mp hg with h | h
      · have := pow_pos (abs_pos.mpr h) 2; rw [sq_abs] at this; nlinarith [sq_nonneg Y.c]
      · have := pow_pos (abs_pos.mpr h) 2; rw [sq_abs] at this; nlinarith [sq_nonneg Y.b]
    rcases le_total 0 (turn t Y).e with he | he
    · exact ⟨turn t Y, turn_congruent _ _ _, hc, hpos.le, he,
        fun h => absurd h hpos.ne', i1, i2, i3, i4⟩
    · obtain ⟨j1, j2, j3, j4⟩ := reflect_inv (turn t Y)
      refine ⟨reflect (turn t Y), (turn_congruent _ _ _).trans (reflect_congruent _ _), ?_,
        hpos.le, ?_, fun h => absurd h hpos.ne', j1.trans i1, j2.trans i2, j3.trans i3,
        j4.trans i4⟩
      · simp [reflect, hc]
      · simpa [reflect] using he

/-- States with the same invariants are congruent by a symmetry of the polar axis. -/
theorem congruent_of_invariants (α : ℝ) {Y Z : Coeffs} (ha : Y.a = Z.a) (hg : invG Y = invG Z)
    (hh : invH Y = invH Z) (hk : invK Y = invK Z) : PolarCongruent (wave α Y) (wave α Z) := by
  obtain ⟨N, n0, n1, n2, n3, n4, n5, n6, n7, n8⟩ := exists_normal α Y
  obtain ⟨M, m0, m1, m2, m3, m4, m5, m6, m7, m8⟩ := exists_normal α Z
  have a1 : N.a = M.a := by rw [n5, m5, ha]
  have a2 : invG N = invG M := by rw [n6, m6, hg]
  have a3 : invH N = invH M := by rw [n7, m7, hh]
  have a4 : invK N = invK M := by rw [n8, m8, hk]
  have e : N = M := by
    obtain ⟨a, b, c, d, e⟩ := N
    obtain ⟨a', b', c', d', e'⟩ := M
    simp only [invG, invH, invK] at *
    subst n1 m1 a1
    obtain rfl : b = b' := by
      apply (sq_eq_sq₀ n2 m2).mp; linarith
    by_cases hb : b = 0
    · obtain ⟨rfl, hd⟩ := n4 hb
      obtain ⟨rfl, hd'⟩ := m4 hb
      obtain rfl : d = d' := by apply (sq_eq_sq₀ hd hd').mp; linarith
      rfl
    · have hb2 : b ^ 2 ≠ 0 := pow_ne_zero 2 hb
      obtain rfl : d = d' := by
        apply mul_right_cancel₀ hb2; linarith
      obtain rfl : e = e' := by apply (sq_eq_sq₀ n3 m3).mp; linarith
      rfl
  exact n0.trans (e ▸ m0.symm)

end EulerSphere
