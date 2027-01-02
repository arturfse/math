module

public import EulerSphere.Recurrence

@[expose] public section

/-!
# Averages of even monomials over the sphere

`avg (x^(2i) y^(2j) z^(2k)) = (2i-1)!! (2j-1)!! (2k-1)!! / (2(i+j+k)+1)!!`.
-/

open MvPolynomial

noncomputable section
namespace EulerSphere

/-- `df n = (2n - 1)!!`. -/
def df : ℕ → ℝ
  | 0 => 1
  | n + 1 => (2 * n + 1) * df n

theorem df_succ (n : ℕ) : df (n + 1) = (2 * n + 1) * df n := rfl

theorem df_pos (n : ℕ) : 0 < df n := by
  induction n with
  | zero => norm_num [df]
  | succ n ih => rw [df]; positivity

/-- The normalized integral. -/
def avg : R →ₗ[ℝ] ℝ := (area.real Set.univ)⁻¹ • I

theorem avg_def (p : R) : avg p = (area.real Set.univ)⁻¹ * I p := rfl

theorem avg_one : avg 1 = 1 := by
  rw [avg_def, I_one, inv_mul_cancel₀ area_pos.ne']

theorem avg_gen {i j : Fin 3} (hne : i ≠ j) (p : R) : avg (gen i j p) = 0 := by
  rw [avg_def, I_gen hne, mul_zero]

theorem avg_C_mul (a : ℝ) (p : R) : avg (C a * p) = a * avg p := by
  rw [← smul_eq_C_mul, map_smul, smul_eq_mul]

theorem avg_congr {p q : R}
    (h : ∀ x y z : ℝ, x ^ 2 + y ^ 2 + z ^ 2 = 1 → eval ![x, y, z] p = eval ![x, y, z] q) :
    avg p = avg q := by rw [avg_def, avg_def, I_congr h]

def mono (a b k : ℕ) : R := X 0 ^ a * X 1 ^ b * X 2 ^ k

theorem step_x (a b k : ℕ) :
    ((a:ℝ) + 1) * avg (mono a b (k + 2)) = ((k:ℝ) + 1) * avg (mono (a + 2) b k) := by
  have h := avg_gen (show (0 : Fin 3) ≠ 2 by decide) (mono (a + 1) b (k + 1))
  have he : gen 0 2 (mono (a + 1) b (k + 1)) =
      C ((a:ℝ) + 1) * mono a b (k + 2) - C ((k:ℝ) + 1) * mono (a + 2) b k := by
    simp only [mono, Derivation.leibniz, Derivation.leibniz_pow, gen02_0, gen02_1, gen02_2,
      smul_eq_mul, nsmul_eq_mul, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, map_add,
      map_natCast, map_one]
    ring
  rw [he, map_sub, avg_C_mul, avg_C_mul] at h
  linarith

theorem step_y (a b k : ℕ) :
    ((b:ℝ) + 1) * avg (mono a b (k + 2)) = ((k:ℝ) + 1) * avg (mono a (b + 2) k) := by
  have h := avg_gen (show (1 : Fin 3) ≠ 2 by decide) (mono a (b + 1) (k + 1))
  have he : gen 1 2 (mono a (b + 1) (k + 1)) =
      C ((b:ℝ) + 1) * mono a b (k + 2) - C ((k:ℝ) + 1) * mono a (b + 2) k := by
    simp only [mono, Derivation.leibniz, Derivation.leibniz_pow, gen12_0, gen12_1, gen12_2,
      smul_eq_mul, nsmul_eq_mul, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, map_add,
      map_natCast, map_one]
    ring
  rw [he, map_sub, avg_C_mul, avg_C_mul] at h
  linarith

theorem split_mono (a b k : ℕ) :
    avg (mono a b k) = avg (mono (a + 2) b k) + avg (mono a (b + 2) k) + avg (mono a b (k + 2)) := by
  rw [← map_add, ← map_add]
  apply avg_congr
  intro x y z h
  simp only [mono, map_add, map_mul, map_pow, eval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  linear_combination (-(x ^ a * y ^ b * z ^ k)) * h

theorem rec_z (a b k : ℕ) :
    ((a:ℝ) + b + k + 3) * avg (mono a b (k + 2)) = ((k:ℝ) + 1) * avg (mono a b k) := by
  rw [split_mono a b k]
  linarith [step_x a b k, step_y a b k]

theorem rec_x (a b k : ℕ) :
    ((a:ℝ) + b + k + 3) * avg (mono (a + 2) b k) = ((a:ℝ) + 1) * avg (mono a b k) := by
  have hk : ((k:ℝ) + 1) ≠ 0 := by positivity
  apply mul_left_cancel₀ hk
  linear_combination ((a:ℝ) + 1) * rec_z a b k - ((a:ℝ) + b + k + 3) * step_x a b k

theorem rec_y (a b k : ℕ) :
    ((a:ℝ) + b + k + 3) * avg (mono a (b + 2) k) = ((b:ℝ) + 1) * avg (mono a b k) := by
  have hk : ((k:ℝ) + 1) ≠ 0 := by positivity
  apply mul_left_cancel₀ hk
  linear_combination ((b:ℝ) + 1) * rec_z a b k - ((a:ℝ) + b + k + 3) * step_y a b k

theorem close_step {N c M M' A D : ℝ} (hN : 0 < N) (hD : 0 < D) (h : N * M' = c * M)
    (hM : M = A / D) : M' = c * A / (N * D) := by
  rw [hM] at h
  field_simp at h ⊢
  linarith

theorem avg_even_z (k : ℕ) : avg (mono 0 0 (2 * k)) = df k / df (k + 1) := by
  induction k with
  | zero => simp [mono, avg_one, df]
  | succ k ih =>
    have h := rec_z 0 0 (2 * k)
    have r := close_step (by positivity) (df_pos _) h ih
    rw [show 2 * (k + 1) = 2 * k + 2 by ring, r, df_succ k, df_succ (k + 1)]
    push_cast
    congr 2; ring

theorem avg_even_yz (j k : ℕ) :
    avg (mono 0 (2 * j) (2 * k)) = df j * df k / df (j + k + 1) := by
  induction j with
  | zero => simpa [df] using avg_even_z k
  | succ j ih =>
    have h := rec_y 0 (2 * j) (2 * k)
    have r := close_step (by positivity) (df_pos _) h ih
    rw [show 2 * (j + 1) = 2 * j + 2 by ring, r, show j + 1 + k + 1 = (j + k + 1) + 1 by ring,
      df_succ j, df_succ (j + k + 1)]
    push_cast
    congr 1 <;> ring

theorem avg_even (i j k : ℕ) :
    avg (mono (2 * i) (2 * j) (2 * k)) = df i * df j * df k / df (i + j + k + 1) := by
  induction i with
  | zero => simpa [df] using avg_even_yz j k
  | succ i ih =>
    have h := rec_x (2 * i) (2 * j) (2 * k)
    have r := close_step (by positivity) (df_pos _) h ih
    rw [show 2 * (i + 1) = 2 * i + 2 by ring, r,
      show i + 1 + j + k + 1 = (i + j + k + 1) + 1 by ring, df_succ i,
      df_succ (i + j + k + 1)]
    push_cast
    congr 1 <;> ring

/-- The form used by the generated files. -/
theorem avg_term (c : ℝ) (i j k : ℕ) :
    avg (C c * ((X 0 ^ 2) ^ i * (X 1 ^ 2) ^ j * (X 2 ^ 2) ^ k)) =
      c * (df i * df j * df k / df (i + j + k + 1)) := by
  rw [avg_C_mul, ← avg_even, mono, pow_mul, pow_mul, pow_mul]

end EulerSphere
