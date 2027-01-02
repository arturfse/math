module

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NoncommRing

@[expose] public section

/-!
# Spin matrices and rotated frames

The index `a : Fin (N+1)` stands for the state `|j, m⟩` with `j = N/2`, `m = a - N/2`.
-/

namespace AC
open Matrix Polynomial ComplexConjugate

variable {N : ℕ}

/-- `J_z`. -/
noncomputable def Jz (N : ℕ) : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ :=
  Matrix.diagonal fun a => ((a : ℕ) : ℂ) - (N : ℂ) / 2

/-- `J_+`, with `⟨b+1| J_+ |b⟩ = √((b+1)(N-b))`. -/
noncomputable def Jp (N : ℕ) : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ :=
  Matrix.of fun a b => if (a : ℕ) = b + 1 then ((√((a : ℕ) * ((N : ℝ) - b)) : ℝ) : ℂ) else 0

/-- `J_x`. -/
noncomputable def Jx (N : ℕ) : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ :=
  (1 / 2 : ℂ) • (Jp N + (Jp N)ᴴ)

/-- `J_y`. -/
noncomputable def Jy (N : ℕ) : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ :=
  (-Complex.I / 2 : ℂ) • (Jp N - (Jp N)ᴴ)

/-- `n · J`. -/
noncomputable def nJ (N : ℕ) (x y z : ℝ) : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ :=
  (x : ℂ) • Jx N + (y : ℂ) • Jy N + (z : ℂ) • Jz N

/-- Anticoherence to order `t` (Zimba): `⟨ψ| (n·J)^k |ψ⟩` does not depend on the unit vector `n`
for `k = 1, …, t`. -/
def Anticoherent (N t : ℕ) (ψ : Fin (N + 1) → ℂ) : Prop :=
  ψ ≠ 0 ∧ ∀ k, 1 ≤ k → k ≤ t → ∃ c : ℂ, ∀ x y z : ℝ, x ^ 2 + y ^ 2 + z ^ 2 = 1 →
    star ψ ⬝ᵥ ((nJ N x y z) ^ k *ᵥ ψ) = c

/-- The ladder form of `n · J`. -/
noncomputable def Lad (N : ℕ) (p q z : ℂ) : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ :=
  p • Jp N + q • (Jp N)ᴴ + z • Jz N

lemma nJ_eq_Lad (x y z : ℝ) :
    nJ N x y z = Lad N ((x - y * Complex.I) / 2) ((x + y * Complex.I) / 2) z := by
  ext a b
  simp only [nJ, Lad, Jx, Jy, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
  ring

lemma Lad_isHermitian (p : ℂ) (z : ℝ) : (Lad N p (conj p) z).IsHermitian := by
  have h : (Jz N)ᴴ = Jz N := by
    unfold Jz; rw [diagonal_conjTranspose]; congr 1; funext a; simp
  unfold Matrix.IsHermitian Lad
  simp only [conjTranspose_add, conjTranspose_smul, conjTranspose_conjTranspose, h]
  simp only [Complex.star_def, Complex.conj_conj, Complex.conj_ofReal]
  abel

/-- Normalisation of monomials. -/
noncomputable def S (N i : ℕ) : ℝ := √((i.factorial * (N - i).factorial : ℕ) : ℝ)

lemma S_pos (i : ℕ) : 0 < S N i := by
  unfold S; exact Real.sqrt_pos.mpr (by exact_mod_cast Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _))

lemma S_sq (i : ℕ) : S N i ^ 2 = (i.factorial * (N - i).factorial : ℕ) :=
  Real.sq_sqrt (by positivity)

lemma S_up {i : ℕ} (hi : i < N) :
    √((i + 1 : ℝ) * ((N : ℝ) - i)) * S N i = (N - i) * S N (i + 1) := by
  have h1 : (0 : ℝ) ≤ (N : ℝ) - i := by
    have : (i : ℝ) < N := by exact_mod_cast hi
    linarith
  have e : (((i + 1 : ℕ).factorial * (N - (i + 1)).factorial : ℕ) : ℝ) * ((N : ℝ) - i)
      = (i + 1) * ((i.factorial * (N - i).factorial : ℕ) : ℝ) := by
    obtain ⟨d, rfl⟩ : ∃ d, N = i + 1 + d := ⟨N - (i + 1), by omega⟩
    have e1 : i + 1 + d - (i + 1) = d := by omega
    have e2 : i + 1 + d - i = d + 1 := by omega
    rw [e1, e2, Nat.factorial_succ, Nat.factorial_succ]; push_cast; ring
  have h2 : 0 ≤ √((i + 1 : ℝ) * ((N : ℝ) - i)) * S N i :=
    mul_nonneg (Real.sqrt_nonneg _) (S_pos i).le
  have h3 : 0 ≤ ((N : ℝ) - i) * S N (i + 1) := mul_nonneg h1 (S_pos _).le
  rw [← sq_eq_sq₀ h2 h3, mul_pow, mul_pow, S_sq, S_sq, Real.sq_sqrt (by positivity)]
  linear_combination (-((N : ℝ) - i)) * e

lemma S_down {i : ℕ} (hi : i < N) :
    √((i + 1 : ℝ) * ((N : ℝ) - i)) * S N (i + 1) = (i + 1) * S N i := by
  have h1 : (0 : ℝ) < (N : ℝ) - i := by
    have : (i : ℝ) < N := by exact_mod_cast hi
    linarith
  have h := S_up hi
  have hs : √((i + 1 : ℝ) * ((N : ℝ) - i)) ^ 2 = (i + 1) * ((N : ℝ) - i) :=
    Real.sq_sqrt (by positivity)
  have : ((N : ℝ) - i) * (√((i + 1 : ℝ) * ((N : ℝ) - i)) * S N (i + 1))
      = ((N : ℝ) - i) * ((i + 1) * S N i) := by
    linear_combination (-√((i + 1 : ℝ) * ((N : ℝ) - i))) * h + S N i * hs
  exact mul_left_cancel₀ h1.ne' this

lemma Jp_mulVec_zero (g : ℕ → ℂ) :
    (Jp N *ᵥ fun b => g b) 0 = 0 := by
  simp only [Matrix.mulVec, dotProduct, Jp, Matrix.of_apply]
  refine Finset.sum_eq_zero fun b _ => ?_
  rw [ite_eq_right (by simp)]; simp

lemma Jp_mulVec_succ (g : ℕ → ℂ) {i : ℕ} (hi : i + 1 < N + 1) :
    (Jp N *ᵥ fun b => g b) ⟨i + 1, hi⟩ = ((√((i + 1 : ℝ) * ((N : ℝ) - i)) : ℝ) : ℂ) * g i := by
  simp only [Matrix.mulVec, dotProduct, Jp, Matrix.of_apply]
  rw [Finset.sum_eq_single (⟨i, by omega⟩ : Fin (N + 1))]
  · simp
  · intro b _ hb
    rw [ite_eq_right, zero_mul]
    intro h
    exact hb (Fin.ext (by simp only at h ⊢; omega))
  · simp

lemma Jm_mulVec (g : ℕ → ℂ) (i : Fin (N + 1)) :
    ((Jp N)ᴴ *ᵥ fun b => g b) i
      = ((√(((i : ℕ) + 1 : ℝ) * ((N : ℝ) - (i : ℕ))) : ℝ) : ℂ) * g (i + 1) := by
  simp only [Matrix.mulVec, dotProduct, Jp, Matrix.conjTranspose_apply, Matrix.of_apply]
  rcases Nat.lt_or_ge (i : ℕ) N with h | h
  · rw [Finset.sum_eq_single (⟨i + 1, by omega⟩ : Fin (N + 1))]
    · simp
    · intro b _ hb
      rw [ite_eq_right]
      · simp
      · intro h'; exact hb (Fin.ext (by simpa using h'))
    · simp
  · have hi : (i : ℕ) = N := by omega
    rw [Finset.sum_eq_zero]
    · rw [hi]; simp
    · intro b _
      rw [ite_eq_right (by omega)]; simp

/-- `n · J` on unnormalised coefficient sequences. -/
noncomputable def stp (N : ℕ) (p q z : ℂ) (f : ℕ → ℂ) : ℕ → ℂ
  | 0 => q * f 1 + z * (0 - (N : ℂ) / 2) * f 0
  | i + 1 => p * ((N : ℂ) - i) * f i + q * (i + 2) * f (i + 2)
      + z * ((i : ℂ) + 1 - (N : ℂ) / 2) * f (i + 1)

lemma stp_vanish (p q z : ℂ) {f : ℕ → ℂ} (hf : ∀ i, N < i → f i = 0) :
    ∀ i, N < i → stp N p q z f i = 0 := by
  intro i hi
  obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
  rw [stp, hf (k + 2) (by omega), hf (k + 1) hi]
  rcases Nat.lt_or_ge N k with h | h
  · rw [hf k h]; ring
  · obtain rfl : k = N := by omega
    ring

lemma Lad_mulVec (p q z : ℂ) {f : ℕ → ℂ} (hf : ∀ i, N < i → f i = 0) :
    (Lad N p q z *ᵥ fun a : Fin (N + 1) => (S N a : ℂ) * f a)
      = fun a : Fin (N + 1) => (S N a : ℂ) * stp N p q z f a := by
  funext a
  have hz : (Jz N *ᵥ fun b : Fin (N + 1) => (S N b : ℂ) * f b) a
      = (((a : ℕ) : ℂ) - (N : ℂ) / 2) * ((S N a : ℂ) * f a) := by
    unfold Jz; rw [mulVec_diagonal]
  have hm := Jm_mulVec (N := N) (fun i => (S N i : ℂ) * f i) a
  simp only [Lad, add_mulVec, smul_mulVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hz, hm]
  have hdown : ((√(((a : ℕ) + 1 : ℝ) * ((N : ℝ) - (a : ℕ))) : ℝ) : ℂ)
      * ((S N (a + 1) : ℂ) * f (a + 1)) = (a + 1) * (S N a : ℂ) * f (a + 1) := by
    rcases Nat.lt_or_ge (a : ℕ) N with h | h
    · have := S_down h
      have h' : ((√(((a : ℕ) + 1 : ℝ) * ((N : ℝ) - (a : ℕ))) : ℝ) : ℂ) * (S N (a + 1) : ℂ)
          = ((a : ℕ) + 1) * (S N a : ℂ) := by exact_mod_cast this
      rw [← mul_assoc, h']
    · rw [hf (a + 1) (by omega)]; simp
  rw [hdown]
  obtain ⟨a, ha⟩ := a
  cases a with
  | zero =>
    have := Jp_mulVec_zero (N := N) (fun i => (S N i : ℂ) * f i)
    have h0 : (Jp N *ᵥ fun b : Fin (N + 1) => (S N b : ℂ) * f b) ⟨0, ha⟩ = 0 := this
    rw [h0]; simp only [stp]; push_cast; ring
  | succ i =>
    have h1 := Jp_mulVec_succ (N := N) (fun i => (S N i : ℂ) * f i) ha
    rw [h1]
    have h' : ((√((i + 1 : ℝ) * ((N : ℝ) - i)) : ℝ) : ℂ) * (S N i : ℂ)
        = ((N : ℂ) - i) * (S N (i + 1) : ℂ) := by exact_mod_cast S_up (by omega : i < N)
    simp only [stp]
    push_cast
    linear_combination (p * f i) * h'

end AC
