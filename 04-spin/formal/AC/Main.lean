module

public import AC.Necessary
public import AC.Icosahedron

@[expose] public section

/-!
# Main results
-/

namespace AC
open Matrix ComplexConjugate

/-- **Equality case.** The bound `N = ⌊(t+2)²/4⌋` is attained by some state if and only if
`t ∈ {1, 2, 3, 5}`. -/
theorem tight_iff {t : ℕ} (ht : 1 ≤ t) :
    (∃ ψ, Anticoherent ((t + 2) ^ 2 / 4) t ψ) ↔ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 5 := by
  constructor
  · rintro ⟨ψ, h⟩; exact tight_necessary ht h
  · rintro (rfl | rfl | rfl | rfl)
    · exact example_one
    · exact example_two
    · exact example_three
    · exact example_five

/-- Order `j` is possible for spin `j = t` only when `t ≤ 3`. -/
theorem half_iff {t : ℕ} (ht : 1 ≤ t) :
    (∃ ψ, Anticoherent (2 * t) t ψ) ↔ t = 1 ∨ t = 2 ∨ t = 3 := by
  constructor
  · rintro ⟨ψ, h⟩
    have hb := anticoherent_bound (by omega) ht h
    have h4 : (t + 2) ^ 2 < 4 * (2 * t + 1) := by omega
    have : t < 4 := by
      by_contra hcon
      push Not at hcon
      nlinarith
    omega
  · rintro (rfl | rfl | rfl)
    · exact example_one
    · exact example_two
    · exact example_three

/-! ## Sanity checks for the matrices -/

/-- `[J_z, J_+] = J_+`. -/
theorem comm_Jz_Jp (N : ℕ) : Jz N * Jp N - Jp N * Jz N = Jp N := by
  ext a b
  rw [Matrix.sub_apply, Jz, diagonal_mul, mul_diagonal]
  simp only [Jp, Matrix.of_apply]
  split_ifs with h
  · rw [h]; push_cast; ring
  · ring

/-- `[J_+, J_-] = 2 J_z`. -/
theorem comm_Jp_Jm (N : ℕ) : Jp N * (Jp N)ᴴ - (Jp N)ᴴ * Jp N = (2 : ℂ) • Jz N := by
  have hJ : ∀ v : ℕ → ℂ, ((Jp N * (Jp N)ᴴ - (Jp N)ᴴ * Jp N) *ᵥ fun b : Fin (N + 1) => v b)
      = ((2 : ℂ) • Jz N) *ᵥ fun b : Fin (N + 1) => v b := by
    intro v
    funext a
    rw [sub_mulVec, Pi.sub_apply, ← mulVec_mulVec, ← mulVec_mulVec, smul_mulVec, Pi.smul_apply, Jz,
      mulVec_diagonal]
    have hm : ((Jp N)ᴴ *ᵥ fun b : Fin (N + 1) => v b)
        = fun i : Fin (N + 1) => (fun i : ℕ =>
          ((√((i + 1 : ℝ) * ((N : ℝ) - i)) : ℝ) : ℂ) * v (i + 1)) i := by
      funext i; exact Jm_mulVec v i
    have hp : (Jp N *ᵥ fun b : Fin (N + 1) => v b)
        = fun i : Fin (N + 1) => (fun i : ℕ => match i with
          | 0 => 0
          | i + 1 => ((√((i + 1 : ℝ) * ((N : ℝ) - i)) : ℝ) : ℂ) * v i) i := by
      funext ⟨i, hi⟩
      cases i with
      | zero => exact Jp_mulVec_zero v
      | succ i => exact Jp_mulVec_succ v hi
    have hsq : ∀ i : ℕ, i ≤ N → ((√((i + 1 : ℝ) * ((N : ℝ) - i)) : ℝ) : ℂ)
        * ((√((i + 1 : ℝ) * ((N : ℝ) - i)) : ℝ) : ℂ) = (i + 1) * ((N : ℂ) - i) := by
      intro i hi
      have : (i : ℝ) ≤ N := by exact_mod_cast hi
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (mul_nonneg (by positivity) (by linarith))]
      push_cast; ring
    rw [hm, hp]
    obtain ⟨i, hi⟩ := a
    have e2 := Jm_mulVec (N := N) (fun i : ℕ => match i with
          | 0 => 0
          | i + 1 => ((√((i + 1 : ℝ) * ((N : ℝ) - i)) : ℝ) : ℂ) * v i) ⟨i, hi⟩
    rw [e2]
    cases i with
    | zero =>
      have e1 := Jp_mulVec_zero (N := N) (fun i : ℕ =>
          ((√((i + 1 : ℝ) * ((N : ℝ) - i)) : ℝ) : ℂ) * v (i + 1))
      have e1' : (Jp N *ᵥ fun i : Fin (N + 1) => (fun i : ℕ =>
          ((√((i + 1 : ℝ) * ((N : ℝ) - i)) : ℝ) : ℂ) * v (i + 1)) i) ⟨0, hi⟩ = 0 := e1
      rw [e1']
      have h0 := hsq 0 (by omega)
      simp only [smul_eq_mul]
      push_cast at h0 ⊢
      linear_combination (-v 0) * h0
    | succ i =>
      rw [Jp_mulVec_succ (N := N) (fun i : ℕ =>
          ((√((i + 1 : ℝ) * ((N : ℝ) - i)) : ℝ) : ℂ) * v (i + 1)) hi]
      have h0 := hsq i (by omega)
      have h1 := hsq (i + 1) (by omega)
      simp only [smul_eq_mul]
      push_cast at h0 h1 ⊢
      linear_combination v (i + 1) * h0 - v (i + 1) * h1
  refine Matrix.ext_of_mulVec_single fun j => ?_
  have := hJ (fun b => if b = (j : ℕ) then 1 else 0)
  have e : (fun b : Fin (N + 1) => if (b : ℕ) = (j : ℕ) then (1 : ℂ) else 0) = Pi.single j 1 := by
    funext b
    rw [Pi.single_apply]
    simp only [Fin.ext_iff]
  rw [e] at this
  exact this

end AC
