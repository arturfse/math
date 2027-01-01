module

public import ForgetDB.Harmonics.Angular.Fourier
public import ForgetDB.Harmonics.Angular.Rodrigues
public import Mathlib.Tactic.FieldSimp

/-! Probability area measure in height and azimuth coordinates. The two
radial powers are those of a harmonic and of its linear factor. -/

@[expose] public section
noncomputable section
open Real Polynomial Finset
namespace ForgetDB.Harmonics.Angular

variable {n : ℕ}

def N (n : ℕ) : ℝ := 2 * (n:ℝ) + 1
def lambda (n : ℕ) : ℝ := (n:ℝ) * ((n:ℝ) + 1)
def order (i : Fin n) : ℝ := (i.val:ℝ) + 1
def q (i : Fin n) : ℝ[X] := base (n - (i.val+1)) (i.val+1)
def radius (z : ℝ) : ℝ := √(1 - z^2)

def radialPart (s : ℕ) (r z : ℝ) (i : Fin n) : ℝ :=
  r^(i.val+s) * (q i).eval z

def amplitude (s : ℕ) (z : ℝ) (i : Fin n) : ℝ := radialPart s (radius z) z i

/-- Integrate dφ dz / (4π). The angular average already includes 1/(2π). -/
def sphere (f : ℝ → ℝ → ℝ) : ℝ := (∫ z in (-1:ℝ)..1, average (f z)) / 2

def inner (f g : ℝ → ℝ → ℝ) : ℝ := sphere fun z t => f z t * g z t

/-- Degrees m=1,…,n. The index i is m−1. -/
def harmonic (A : Fin n → Coeff) (z t : ℝ) : ℝ := wave A 1 (amplitude 1 z) t

def dot (a b : Coeff) : ℝ := a.a * b.a + a.b * b.b
def det (a b : Coeff) : ℝ := a.a * b.b - a.b * b.a

def T (A B : Fin n → Coeff) : ℝ := ∑ i, det (A i) (B i) / order i

theorem order_pos (i : Fin n) : 0 < order i := by unfold order; positivity

theorem q_norm (i : Fin n) : radial (i.val+1) (q i) = 4 := by
  rw [q, base_norm, target, ite_eq_right (by omega)]

theorem q_integral (i : Fin n) : radial i.val (q i) / 2 = N n / order i := by
  have h : Orthogonal (n-(i.val+1)) i.val (q i) := base_orthogonal _ _
  have he := h.integral
  have hs : ((n-(i.val+1) : ℕ) : ℝ) + i.val + 1 = n := by
    exact_mod_cast (show n - (i.val+1) + i.val + 1 = n by omega)
  rw [hs, q_norm] at he
  rw [eq_div_iff (order_pos i).ne']
  unfold order N
  linarith

@[fun_prop]
theorem continuous_amplitude (s : ℕ) (i : Fin n) :
    Continuous (fun z => amplitude s z i) := by
  unfold amplitude radialPart radius
  exact Continuous.mul (by fun_prop) (q i).differentiable.continuous

theorem amplitude_square (s : ℕ) (i : Fin n) :
    (∫ z in (-1:ℝ)..1, amplitude s z i ^ 2) = radial (i.val+s) (q i) := by
  apply intervalIntegral.integral_congr
  intro z hz
  rw [Set.uIcc_of_le (by norm_num : (-1:ℝ) ≤ 1)] at hz
  have hn : 0 ≤ 1 - z^2 := by nlinarith [hz.1, hz.2]
  simp only [amplitude, radialPart, radius, v, eval_mul, eval_pow, eval_sub, eval_one, eval_X]
  rw [mul_pow, ← pow_mul, Nat.mul_comm, pow_mul, Real.sq_sqrt hn]

theorem integrate_diagonal (s : ℕ) (D : Fin n → ℝ) :
    (∫ z in (-1:ℝ)..1, ∑ i, amplitude s z i ^ 2 * D i) / 2 =
      ∑ i, radial (i.val+s) (q i) / 2 * D i := by
  rw [intervalIntegral.integral_finsetSum (f := fun i z => amplitude s z i ^ 2 * D i) (fun i _ =>
    (((continuous_amplitude s i).pow 2).mul continuous_const).intervalIntegrable _ _),
    div_eq_mul_inv, sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [intervalIntegral.integral_mul_const, amplitude_square]
  ring

/-- The nonzonal coordinates are orthonormal for the sphere integral. -/
theorem inner_harmonic (A B : Fin n → Coeff) :
    inner (harmonic A) (harmonic B) = ∑ i, dot (A i) (B i) := by
  have he (z : ℝ) : average (fun t => harmonic A z t * harmonic B z t) =
      ∑ i, amplitude 1 z i ^ 2 * (dot (A i) (B i) / 2) := by
    unfold harmonic
    rw [wave_product]
    exact sum_congr rfl fun i _ => by
      rw [diagonal, ite_eq_right (by omega), sq]
      rfl
  unfold inner sphere
  simp only [he]
  rw [integrate_diagonal]
  refine sum_congr rfl fun i _ => ?_
  rw [q_norm]
  ring

/-- The standard separated form includes a zonal coefficient. -/
structure Expansion (n : ℕ) where
  zonal : ℝ
  modes : Fin n → Coeff

def Expansion.value (A : Expansion n) (z t : ℝ) : ℝ :=
  A.zonal * (base n 0).eval z + harmonic A.modes z t

theorem harmonic_pole (A : Fin n → Coeff) (t : ℝ) : harmonic A 1 t = 0 := by
  simp [harmonic, wave, amplitude, radialPart, radius]

theorem Expansion.pole (A : Expansion n) :
    A.value 1 0 = 0 ↔ A.zonal = 0 := by
  rw [value, harmonic_pole, add_zero, mul_eq_zero]
  simp [base_endpoint]

theorem Expansion.at_zero {A : Expansion n} (h : A.value 1 0 = 0) :
    A.value = harmonic A.modes := by
  funext z t
  rw [value, A.pole.mp h, zero_mul, zero_add]

end ForgetDB.Harmonics.Angular
