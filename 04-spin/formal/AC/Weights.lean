module

public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# Spectral weights of a Hermitian matrix with a given full set of eigenvectors
-/

namespace AC
open Matrix ComplexConjugate

/-- If the columns of `W` are nonzero eigenvectors of the Hermitian matrix `A` with distinct real
eigenvalues `l`, then `ψ` has nonnegative spectral weights. -/
lemma spectral_weights {n : ℕ} (A W : Matrix (Fin n) (Fin n) ℂ) (hA : A.IsHermitian)
    (l : Fin n → ℝ) (hl : Function.Injective l)
    (hAW : A * W = W * diagonal fun a => (l a : ℂ)) (hW : ∀ a, ∃ i, W i a ≠ 0)
    (ψ : Fin n → ℂ) :
    ∃ P : Fin n → ℝ, (∀ a, 0 ≤ P a) ∧ (∀ a, (Wᴴ *ᵥ ψ) a = 0 → P a = 0) ∧
      ∀ k : ℕ, star ψ ⬝ᵥ (A ^ k *ᵥ ψ) = ∑ a, (P a : ℂ) * (l a : ℂ) ^ k := by
  set G := Wᴴ * W with hG
  set Λ : Matrix (Fin n) (Fin n) ℂ := diagonal fun a => (l a : ℂ) with hΛ
  have hcomm : G * Λ = Λ * G := by
    have h1 : (A * W)ᴴ = Λ * Wᴴ := by
      have h0 : Λᴴ = Λ := by
        rw [hΛ, diagonal_conjTranspose]; congr 1
        funext i; simp
      rw [hAW, conjTranspose_mul, h0]
    have h2 : (A * W)ᴴ = Wᴴ * A := by rw [conjTranspose_mul, hA.eq]
    calc G * Λ = Wᴴ * (W * Λ) := by rw [hG, Matrix.mul_assoc]
      _ = Wᴴ * (A * W) := by rw [hAW]
      _ = (Wᴴ * A) * W := by rw [Matrix.mul_assoc]
      _ = (Λ * Wᴴ) * W := by rw [← h2, h1]
      _ = Λ * G := by rw [hG, Matrix.mul_assoc]
  have hoff : ∀ a b, a ≠ b → G a b = 0 := by
    intro a b hab
    have h := congrFun (congrFun hcomm a) b
    rw [hΛ, mul_diagonal, diagonal_mul] at h
    have h' : G a b * ((l b : ℂ) - l a) = 0 := by linear_combination h
    refine (mul_eq_zero.mp h').resolve_right ?_
    refine sub_ne_zero.mpr fun e => hab (hl ?_).symm
    exact_mod_cast e
  set d : Fin n → ℝ := fun a => ∑ i, Complex.normSq (W i a) with hd
  have hdpos : ∀ a, 0 < d a := by
    intro a
    obtain ⟨i, hi⟩ := hW a
    exact Finset.sum_pos' (fun i _ => Complex.normSq_nonneg _)
      ⟨i, Finset.mem_univ i, Complex.normSq_pos.mpr hi⟩
  have hGd : G = diagonal fun a => (d a : ℂ) := by
    ext a b
    rcases eq_or_ne a b with rfl | hab
    · rw [diagonal_apply_eq, hG, Matrix.mul_apply, hd]
      push_cast
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [conjTranspose_apply, Complex.normSq_eq_conj_mul_self]; rfl
    · rw [hoff a b hab, diagonal_apply_ne _ hab]
  set D' : Matrix (Fin n) (Fin n) ℂ := diagonal fun a => ((d a)⁻¹ : ℂ) with hD'
  have hinv : (D' * Wᴴ) * W = 1 := by
    rw [Matrix.mul_assoc, ← hG, hGd, hD', diagonal_mul_diagonal, ← diagonal_one]
    congr 1; funext a
    have : (d a : ℂ) ≠ 0 := by exact_mod_cast (hdpos a).ne'
    simp [this]
  have hinv' : W * (D' * Wᴴ) = 1 := mul_eq_one_comm.mp hinv
  have hpow : ∀ k : ℕ, A ^ k * W = W * Λ ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ', Matrix.mul_assoc, ih, ← Matrix.mul_assoc, hAW, Matrix.mul_assoc,
        ← pow_succ']
  set φ := Wᴴ *ᵥ ψ with hφ
  refine ⟨fun a => Complex.normSq (φ a) / d a,
    fun a => div_nonneg (Complex.normSq_nonneg _) (hdpos a).le, fun a h => by simp [h], ?_⟩
  intro k
  have e1 : A ^ k = W * (Λ ^ k * D') * Wᴴ := by
    calc A ^ k = A ^ k * (W * (D' * Wᴴ)) := by rw [hinv', Matrix.mul_one]
      _ = (A ^ k * W) * (D' * Wᴴ) := by rw [Matrix.mul_assoc]
      _ = W * (Λ ^ k * D') * Wᴴ := by rw [hpow]; simp only [Matrix.mul_assoc]
  have e2 : star ψ ⬝ᵥ (A ^ k *ᵥ ψ) = star φ ⬝ᵥ ((Λ ^ k * D') *ᵥ φ) := by
    rw [e1, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, hφ, star_mulVec,
      conjTranspose_conjTranspose]
  rw [e2, hΛ, diagonal_pow, hD', diagonal_mul_diagonal]
  simp only [dotProduct, mulVec_diagonal, Pi.star_apply, Pi.pow_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  push_cast
  rw [Complex.normSq_eq_conj_mul_self]
  simp only [Complex.star_def]
  ring

end AC
