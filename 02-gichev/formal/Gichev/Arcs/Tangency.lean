module

public import ForgetDB.Harmonics.Gichev.Smooth

@[expose] public section

/- This independent check concerns only the explanatory parenthesis in Gichev.
The inequality and its proof use the product of branch counts throughout. -/
namespace GichevTangency
noncomputable section

def plus (e x y z : ℝ) : ℝ := x*z + (x^2-y^2) + e*(2*z^2-x^2-y^2)
def minus (e x y z : ℝ) : ℝ := x*z - (x^2-y^2) - e*(2*z^2-x^2-y^2)

open MvPolynomial ForgetDB.Harmonics.Signed

def quad (a e : ℝ) : Form :=
  X 0 * X 2 + C a * ((X 0 * X 0 - X 1 * X 1) +
    C e * (X 2 * X 2 + X 2 * X 2 - X 0 * X 0 - X 1 * X 1))

theorem quad_harmonic (a e : ℝ) : Harmonic 2 (quad a e) := by
  constructor
  · have h (i j : Fin 3) : (X i * X j : Form).IsHomogeneous 2 :=
      (isHomogeneous_X ℝ i).mul (isHomogeneous_X ℝ j)
    exact (h 0 2).add ((((h 0 0).sub (h 1 1)).add
      (((((h 2 2).add (h 2 2)).sub (h 0 0)).sub (h 1 1)).C_mul e)).C_mul a)
  · simp [quad, Fin.sum_univ_succ, Pi.single_apply]
    ring

theorem eval_pair (e : ℝ) (v : Fin 3 → ℝ) :
    eval v (quad 1 e) = plus e (v 0) (v 1) (v 2) ∧
    eval v (quad (-1) e) = minus e (v 0) (v 1) (v 2) := by
  constructor <;> simp [quad, plus, minus] <;> ring

def common (e x y z : ℝ) : Prop :=
  x^2+y^2+z^2 = 1 ∧ plus e x y z = 0 ∧ minus e x y z = 0

/-- At e = 0, the only common point in the northern hemisphere is its pole. -/
theorem unique_north (x y z : ℝ) (hz : 0 < z) :
    common 0 x y z ↔ x = 0 ∧ y = 0 ∧ z = 1 := by
  constructor
  · rintro ⟨h,h₁,h₂⟩
    unfold plus at h₁
    unfold minus at h₂
    have hx : x*z = 0 := by linarith
    have hx' := (mul_eq_zero.mp hx).resolve_right (ne_of_gt hz)
    subst x
    have hy : y^2 = 0 := by linarith
    have hy' : y = 0 := by nlinarith
    subst y
    exact ⟨rfl,rfl,by nlinarith⟩
  · rintro ⟨rfl,rfl,rfl⟩
    norm_num [common,plus,minus]

/-- At the pole both affine forms have linear part x. -/
theorem first_order (x y t : ℝ) :
    plus 0 (t*x) (t*y) 1 = t*x+t^2*(x^2-y^2) ∧
    minus 0 (t*x) (t*y) 1 = t*x-t^2*(x^2-y^2) := by
  unfold plus minus
  constructor <;> ring

/-- There are arbitrarily small positive parameters e for which two distinct
common points on the unit sphere are arbitrarily close to the north pole. -/
theorem splitting (δ : ℝ) (hd : 0 < δ) :
    ∃ e y z : ℝ, 0 < e ∧ e < δ ∧ 0 < y ∧ 0 < z ∧ y ≠ -y ∧
      y^2 + (z-1)^2 < δ^2 ∧ common e 0 y z ∧ common e 0 (-y) z := by
  let y := min δ 1 / 4
  have hp : 0 < y := div_pos (lt_min hd zero_lt_one) (by norm_num)
  have hy : 4*y ≤ δ := by dsimp [y]; linarith [min_le_left δ (1:ℝ)]
  have h1 : 4*y ≤ 1 := by dsimp [y]; linarith [min_le_right δ (1:ℝ)]
  have hy2 : y^2 ≤ y/4 := by nlinarith
  let z := Real.sqrt (1-y^2)
  have hz : 0 < z := Real.sqrt_pos.mpr (by linarith)
  have hz2 : z^2 = 1-y^2 := Real.sq_sqrt (by linarith)
  have hz1 : z ≤ 1 := by nlinarith
  have hdist : y^2 + (z-1)^2 < δ^2 := by
    have h : (z-1)^2 ≤ y^2 := by nlinarith [mul_nonneg hz.le (sub_nonneg.mpr hz1)]
    nlinarith [mul_self_le_mul_self (by linarith : 0 ≤ 4*y) hy]
  let e := y^2 / (2-3*y^2)
  have hden : 1 < 2-3*y^2 := by linarith
  have he : 0 < e := div_pos (pow_pos hp _) (by linarith)
  have hδ : e < δ := by
    apply (div_lt_iff₀ (by linarith : 0 < 2-3*y^2)).mpr
    nlinarith
  have hrel : e*(2*z^2-y^2) = y^2 := by
    rw [show 2*z^2-y^2 = 2-3*y^2 by linarith]
    exact div_mul_cancel₀ _ (by linarith)
  refine ⟨e, y, z, he, hδ, hp, hz, by linarith, hdist, ?_, ?_⟩ <;>
    unfold common plus minus <;> simp only [neg_sq,zero_mul,zero_pow (by decide : 2 ≠ 0)] <;>
    constructor <;> first | linarith | constructor <;> linarith

end
end GichevTangency
