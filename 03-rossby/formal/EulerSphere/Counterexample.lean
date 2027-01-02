module

public import EulerSphere.Recurrence
public import EulerSphere.Determinacy

@[expose] public section

/-!
# The conjecture of Remark 6.3 in arXiv:2305.03279v4 is false

For every `α ≠ 0` the states `α(sin θ + W)` and `α(sin θ - W)`,
`W = (3 sin²θ - 1)/2 + √2 cos²θ cos 2φ`, are rearrangements of each other,
but no orthogonal transformation of the sphere maps one to the other.
-/

open MeasureTheory MvPolynomial

noncomputable section
namespace EulerSphere

theorem wave_continuous (α : ℝ) (Y : Coeffs) : Continuous (wave α Y) := by
  have h0 := coord_continuous 0
  have h1 := coord_continuous 1
  have h2 := coord_continuous 2
  unfold wave harmonic
  fun_prop

theorem antipode_coord (u : Sphere) (i : Fin 3) : (move antipode u).val i = -u.val i := by
  simp [move, antipode]

theorem value_FF (u : Sphere) : value FF u = wave 1 special u := by
  simp only [value, FF, cc, wave, harmonic, special, map_add, map_sub, map_mul, map_pow, eval_C,
    eval_X]
  ring

theorem wave_special (α : ℝ) (u : Sphere) :
    wave α (special.smul α) u = α * value FF u := by
  rw [value_FF]; simp only [wave, harmonic, Coeffs.smul]; ring

theorem wave_special_neg (α : ℝ) (u : Sphere) :
    wave α (special.smul (-α)) u = -α * value FF (move antipode u) := by
  rw [value_FF]; simp only [wave, harmonic, Coeffs.smul, antipode_coord]; ring

theorem moments_FF_odd (n : ℕ) : ∫ u, value FF u ^ (2 * n + 1) ∂area = 0 := by
  have h := I_FF_odd n
  rw [I_def] at h
  simpa [value] using h

/-- The two exceptional states are rearrangements of each other. -/
theorem special_rearrangement (α : ℝ) :
    Rearrangement (wave α (special.smul α)) (wave α (special.smul (-α))) := by
  apply rearrangement_of_moments (wave_continuous _ _) (wave_continuous _ _)
  intro n
  simp only [wave_special, wave_special_neg, mul_pow, integral_const_mul]
  rw [integral_move antipode (f := fun u => value FF u ^ n) ((value_continuous FF).pow n)]
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · rw [Even.neg_pow (even_two_mul k)]
  · rw [moments_FF_odd, mul_zero, mul_zero]

/-- A point of the sphere with given coordinates. -/
def pt (x y z : ℝ) (h : x ^ 2 + y ^ 2 + z ^ 2 = 1) : Sphere :=
  ⟨WithLp.toLp 2 ![x, y, z], by
    rw [Metric.mem_sphere, dist_zero_right, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one,
      EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, one_pow]
    exact h⟩

theorem pt_0 {x y z : ℝ} (h) : (pt x y z h).val 0 = x := rfl
theorem pt_1 {x y z : ℝ} (h) : (pt x y z h).val 1 = y := rfl
theorem pt_2 {x y z : ℝ} (h) : (pt x y z h).val 2 = z := rfl

theorem sqrt_two_bounds : (1.41 : ℝ) < √2 ∧ √2 < 1.42 := by
  constructor
  · exact (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  · exact (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)

/-- The maximum `2` of the exceptional function is attained only at the north pole. -/
theorem max_only_north (u : Sphere) (hu : wave 1 special u = 2) : u.val = north := by
  have hs : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  obtain ⟨hl, hr⟩ := sqrt_two_bounds
  have h := on_sphere u
  simp only [wave, harmonic, special] at hu
  generalize hx : u.val 0 = x at *
  generalize hy : u.val 1 = y at *
  generalize hz : u.val 2 = z at *
  generalize √2 = s at *
  have hz1 : z ≤ 1 := by nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg (z - 1)]
  have hz2 : -1 ≤ z := by nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg (z + 1)]
  have key : (1 - z) * ((5 / 2 - s) + (3 / 2 - s) * z) + 2 * s * y ^ 2 = 0 := by
    linear_combination -hu + s * h
  have hp : 1 ≤ (5 / 2 - s) + (3 / 2 - s) * z := by nlinarith
  have hy2 : 0 ≤ 2 * s * y ^ 2 := by positivity
  have hz3 : z = 1 := by nlinarith
  have hx0 : x = 0 := by nlinarith [sq_nonneg x, sq_nonneg y]
  have hy0 : y = 0 := by nlinarith [sq_nonneg x, sq_nonneg y]
  ext i
  fin_cases i
  · simpa [north, hx] using hx0
  · simpa [north, hy] using hy0
  · simpa [north, hz] using hz3

/-- No orthogonal transformation maps one exceptional state to the other. -/
theorem special_not_congruent {α : ℝ} (hα : α ≠ 0) (L : Space ≃ₗᵢ[ℝ] Space) :
    ¬ ∀ x, wave α (special.smul (-α)) x = wave α (special.smul α) (move L x) := by
  intro h
  have hs : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  obtain ⟨hl, hr⟩ := sqrt_two_bounds
  have hpos : 0 < 12 * √2 - 16 := by linarith
  set w := √(12 * √2 - 16) with hw
  have hw2 : w ^ 2 = 12 * √2 - 16 := Real.sq_sqrt hpos.le
  have hwp : 0 < w := Real.sqrt_pos.mpr hpos
  have hp (t : ℝ) (ht : t ^ 2 = 1) : (0:ℝ) ^ 2 + (t * w) ^ 2 + (3 - 2 * √2) ^ 2 = 1 := by
    linear_combination (w ^ 2) * ht + hw2 + 4 * hs
  have value_at (t : ℝ) (ht : t ^ 2 = 1) :
      (move L (pt 0 (t * w) (3 - 2 * √2) (hp t ht))).val = north := by
    apply max_only_north
    have e := h (pt 0 (t * w) (3 - 2 * √2) (hp t ht))
    have e1 : wave α (special.smul α) (move L (pt 0 (t * w) (3 - 2 * √2) (hp t ht))) =
        α * wave 1 special (move L (pt 0 (t * w) (3 - 2 * √2) (hp t ht))) := by
      rw [wave_special, value_FF]
    have e2 : wave α (special.smul (-α)) (pt 0 (t * w) (3 - 2 * √2) (hp t ht)) = α * 2 := by
      simp only [wave, harmonic, special, Coeffs.smul, pt_0, pt_1, pt_2]
      linear_combination (α * √2 * w ^ 2) * ht + α * √2 * hw2 + (6 * α) * hs
    rw [e2, e1] at e
    exact (mul_left_cancel₀ hα e).symm
  have a := value_at 1 (by norm_num)
  have b := value_at (-1) (by norm_num)
  have hab := L.injective (a.trans b.symm)
  have h1 := congrArg (fun v : Space => v 1) hab
  change 1 * w = -1 * w at h1
  linarith

theorem conjecture_false : ¬ Conjecture := by
  intro h
  have hne : harmonic special ≠ 0 := by
    intro h0
    have h1 := congrFun h0 (pt 1 0 0 (by norm_num))
    simp only [harmonic, special, pt_0, pt_1, pt_2, Pi.zero_apply] at h1
    nlinarith [sqrt_two_bounds.1]
  have e1 : special.smul 1 = special := by simp [Coeffs.smul]
  have hr := special_rearrangement 1
  rw [e1] at hr
  obtain ⟨L, _, hL⟩ := (h 1 special one_ne_zero hne _).mp hr
  exact special_not_congruent one_ne_zero L (by rw [e1]; exact hL)

end EulerSphere
