module

public import EulerSphere.Mean

@[expose] public section

/-!
# The certificate: all odd moments of `F = z + (3z² - 1)/2 + √2 (x² - y²)` vanish

With `c = √2 (x² - y²)` and tangential gradients on the sphere, the vector fields
`V₁ = H₁∇z + K₁∇c`, `V₀ = H₀∇z + K₀∇c` satisfy
`∇F·V₁ = 4F(F² - 4)`, `div V₁ + ∇F·V₀ = 12F² - 16`, `div V₀ = 3F`.
Hence `(4m² - 1) ∫ F^m = 16 (m - 1)² ∫ F^(m-2)` for `m ≥ 2`, and `∫ F = 0`.
-/

open MvPolynomial

noncomputable section
namespace EulerSphere

theorem gen_C (i j : Fin 3) (a : ℝ) : gen i j (C a) = 0 := (gen i j).map_algebraMap a

theorem gen01_0 : gen 0 1 (X 0) = X 1 := by simp [gen_apply, pderiv_X]
theorem gen01_1 : gen 0 1 (X 1) = -X 0 := by simp [gen_apply, pderiv_X]
theorem gen01_2 : gen 0 1 (X 2) = 0 := by simp [gen_apply, pderiv_X]
theorem gen02_0 : gen 0 2 (X 0) = X 2 := by simp [gen_apply, pderiv_X]
theorem gen02_1 : gen 0 2 (X 1) = 0 := by simp [gen_apply, pderiv_X]
theorem gen02_2 : gen 0 2 (X 2) = -X 0 := by simp [gen_apply, pderiv_X]
theorem gen12_0 : gen 1 2 (X 0) = 0 := by simp [gen_apply, pderiv_X]
theorem gen12_1 : gen 1 2 (X 1) = X 2 := by simp [gen_apply, pderiv_X]
theorem gen12_2 : gen 1 2 (X 2) = -X 1 := by simp [gen_apply, pderiv_X]

/-- `div (h ∇g)` on the sphere. -/
def dv (g h : R) : R :=
  gen 0 1 (h * gen 0 1 g) + gen 0 2 (h * gen 0 2 g) + gen 1 2 (h * gen 1 2 g)

theorem I_dv (g h : R) : I (dv g h) = 0 := by
  rw [dv, map_add, map_add, I_gen (by decide), I_gen (by decide), I_gen (by decide)]
  norm_num

theorem dv_pow (F g h : R) (n : ℕ) :
    dv g (F ^ (n + 1) * h) = F ^ (n + 1) * dv g h + ((n : R) + 1) * F ^ n * (Gam F g * h) := by
  simp only [dv, Gam, Derivation.leibniz, Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul,
    Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
  ring

/-- `√2 (x² - y²)`. -/
def cc : R := C √2 * (X 0 ^ 2 - X 1 ^ 2)
/-- The exceptional function. -/
def FF : R := X 2 + C (3 / 2) * X 2 ^ 2 + C (-1 / 2) + cc
def H1 : R := C (-9 / 2) * X 2 ^ 3 + C (-15 / 2) * X 2 ^ 2 + C (-3) * X 2 * cc + C (1 / 2) * X 2
  + C (-5) * cc + C (-9 / 2)
def K1 : R := C (-3 / 2) * X 2 ^ 2 + C (-1) * cc + C (3 / 2)
def H0 : R := C (-3 / 2) * X 2 + C (-3 / 2)
def K0 : R := C (-1 / 2)

/-- Evaluate derivatives of explicit polynomials. -/
macro "evalgen" : tactic => `(tactic|
  (simp only [Gam, dv, FF, H1, K1, H0, K0, cc, Derivation.leibniz, Derivation.leibniz_pow,
    map_add, map_sub, map_neg, map_nsmul, gen_C, gen01_0, gen01_1, gen01_2, gen02_0, gen02_1,
    gen02_2, gen12_0, gen12_1, gen12_2, smul_eq_mul, smul_zero, mul_zero, zero_mul, add_zero,
    zero_add, sub_zero]
   simp only [map_add, map_sub, map_neg, map_mul, map_pow, map_nsmul, map_one, map_zero, map_ofNat,
    nsmul_eq_mul, eval_C, eval_X, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]))

section identities
variable {x y z : ℝ} (h : x ^ 2 + y ^ 2 + z ^ 2 = 1)
include h

theorem T1 : eval ![x, y, z] (Gam FF (X 2) * H1 + Gam FF cc * K1) =
    eval ![x, y, z] (4 * FF * (FF ^ 2 - 4)) := by
  have hs : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  evalgen
  generalize √2 = s at hs ⊢
  norm_num
  linear_combination ((4)*y^4*s^3 + (-4)*x^4*s^3 + (-6)*y^2*z^2*s^2 + (-6)*x^2*z^2*s^2
    + (-4)*z^2*s^3 + (4)*y^2*s^3 + (9)*y^2*z^2*s + (-4)*x^2*s^3 + (-9)*x^2*z^2*s + (-6)*z^2*s^2
    + (-27/2)*z^4 + (6)*y^2*s^2 + (18)*y^2*z*s + (6)*x^2*s^2 + (-18)*x^2*z*s + (4)*s^3
    + (8)*z^2*s + (-27)*z^3 + (5)*y^2*s + (-5)*x^2*s + (6)*s^2 + (-6)*z^2 + (-8)*s + (-13)*z
    + (-9/2)) * h + ((4)*z^4*s + (8)*x^2*z^2*s + (6)*z^4 + (-8)*z^2*s + (-8)*x^2*s + (-12)*z^2
    + (4)*s + (6)) * hs

theorem T2 : eval ![x, y, z] (dv (X 2) H1 + dv cc K1 + Gam FF (X 2) * H0 + Gam FF cc * K0) =
    eval ![x, y, z] (12 * FF ^ 2 - 16) := by
  have hs : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  evalgen
  generalize √2 = s at hs ⊢
  norm_num
  linear_combination ((-6)*y^2*s^2 + (-6)*x^2*s^2 + (3)*y^2*s + (-3)*x^2*s + (-6)*s^2
    + (-18)*z^2 + (-21)*z + (-1)) * h + ((6)*z^2 + (-6)) * hs

theorem T3 : eval ![x, y, z] (dv (X 2) H0 + dv cc K0) = eval ![x, y, z] (3 * FF) := by
  evalgen
  generalize √2 = s
  norm_num
  linear_combination (-3/2) * h

theorem T0 : eval ![x, y, z] (dv (X 2) (C (-1 / 2) * X 2 + C (-1 / 2)) + dv cc (C (-1 / 6))) =
    eval ![x, y, z] FF := by
  evalgen
  generalize √2 = s
  norm_num
  linear_combination (-1/2) * h

end identities

theorem I_FF : I FF = 0 := by
  rw [← I_congr (fun x y z h => T0 h), map_add, I_dv, I_dv, add_zero]

theorem recurrence (k : ℕ) :
    (2 * (k:ℝ) + 3) * (2 * k + 5) * I (FF ^ (k + 2)) = 16 * ((k:ℝ) + 1) ^ 2 * I (FF ^ k) := by
  have key : I (dv (X 2) (FF ^ (k + 1) * H0) + dv cc (FF ^ (k + 1) * K0)
      + C ((k:ℝ) + 1) * (dv (X 2) (FF ^ k * H1) + dv cc (FF ^ k * K1))) = 0 := by
    rw [map_add, map_add, I_C_mul, map_add, I_dv, I_dv, I_dv, I_dv]; ring
  have he : I (dv (X 2) (FF ^ (k + 1) * H0) + dv cc (FF ^ (k + 1) * K0)
      + C ((k:ℝ) + 1) * (dv (X 2) (FF ^ k * H1) + dv cc (FF ^ k * K1))) =
      I (C ((2 * (k:ℝ) + 3) * (2 * k + 5)) * FF ^ (k + 2) - C (16 * ((k:ℝ) + 1) ^ 2) * FF ^ k) := by
    apply I_congr
    intro x y z h
    have t1 := T1 h
    have t2 := T2 h
    have t3 := T3 h
    cases k with
    | zero =>
      simp only [dv_pow, pow_zero, one_mul, map_add, map_sub, map_mul, map_pow, map_one, eval_C,
        map_ofNat, Nat.cast_zero, zero_add] at t1 t2 t3 ⊢
      generalize eval ![x, y, z] FF = f at *
      linear_combination t2 + f * t3
    | succ n =>
      simp only [dv_pow, map_add, map_sub, map_mul, map_pow, map_one,
        map_natCast, map_ofNat, Nat.cast_add, Nat.cast_one] at t1 t2 t3 ⊢
      generalize eval ![x, y, z] FF = f at *
      linear_combination (((n:ℝ) + 2) * (n + 1) * f ^ n) * t1 + ((n:ℝ) + 2) * f ^ (n + 1) * t2
        + f ^ (n + 2) * t3
  rw [he, map_sub, I_C_mul, I_C_mul] at key
  linarith

theorem I_FF_odd (n : ℕ) : I (FF ^ (2 * n + 1)) = 0 := by
  induction n with
  | zero => simpa using I_FF
  | succ n ih =>
    have h := recurrence (2 * n + 1)
    rw [ih, mul_zero] at h
    have hp : (2 * ((2 * n + 1 : ℕ):ℝ) + 3) * (2 * ((2 * n + 1 : ℕ):ℝ) + 5) ≠ 0 := by positivity
    exact (mul_eq_zero.mp h).resolve_left hp

end EulerSphere
