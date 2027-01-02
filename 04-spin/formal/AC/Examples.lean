module

public import AC.Spin
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

/-!
# States that attain the bound

The antipodal pair (`N = 2`), the regular tetrahedron (`N = 4`), the octahedron (`N = 6`) and the
icosahedron (`N = 12`).
-/

namespace AC
open Matrix ComplexConjugate

variable {N : ℕ}

lemma Lad_pow_mulVec (p q z : ℂ) {f : ℕ → ℂ} (hf : ∀ i, N < i → f i = 0) (k : ℕ) :
    (∀ i, N < i → ((stp N p q z)^[k] f) i = 0) ∧
    (Lad N p q z ^ k *ᵥ fun a : Fin (N + 1) => (S N a : ℂ) * f a)
      = fun a : Fin (N + 1) => (S N a : ℂ) * ((stp N p q z)^[k] f) a := by
  induction k with
  | zero => exact ⟨by simpa using hf, by simp⟩
  | succ k ih =>
    refine ⟨fun i hi => ?_, ?_⟩
    · rw [Function.iterate_succ_apply']; exact stp_vanish p q z ih.1 i hi
    · rw [pow_succ', ← mulVec_mulVec, ih.2, Lad_mulVec p q z ih.1, Function.iterate_succ_apply']

/-- The expectation value of the `k`-th power on coefficient sequences. -/
noncomputable def expv (N : ℕ) (p q z : ℂ) (f : ℕ → ℂ) (k : ℕ) : ℂ :=
  ∑ a : Fin (N + 1), (((a : ℕ).factorial * (N - a).factorial : ℕ) : ℂ)
    * (conj (f a) * ((stp N p q z)^[k] f) a)

lemma expect_eq (x y z : ℝ) {f : ℕ → ℂ} (hf : ∀ i, N < i → f i = 0) (k : ℕ) :
    star (fun a : Fin (N + 1) => (S N a : ℂ) * f a)
        ⬝ᵥ (nJ N x y z ^ k *ᵥ fun a : Fin (N + 1) => (S N a : ℂ) * f a)
      = expv N ((x - y * Complex.I) / 2) ((x + y * Complex.I) / 2) z f k := by
  rw [nJ_eq_Lad, (Lad_pow_mulVec _ _ _ hf k).2, expv, dotProduct]
  refine Finset.sum_congr rfl fun a _ => ?_
  have h : ((S N a : ℂ)) * (S N a : ℂ) = (((a : ℕ).factorial * (N - a).factorial : ℕ) : ℂ) := by
    have := S_sq (N := N) a
    rw [sq] at this; exact_mod_cast this
  rw [← h]
  simp only [Pi.star_apply, star_mul', Complex.star_def, Complex.conj_ofReal]
  ring

/-- Criterion used for the examples. -/
lemma anticoherent_of_expv {t : ℕ} {f : ℕ → ℂ} (hf : ∀ i, N < i → f i = 0)
    (hne : ∃ i ≤ N, f i ≠ 0)
    (h : ∀ k, 1 ≤ k → k ≤ t → ∃ c : ℂ, ∀ p q z : ℂ, z ^ 2 + 4 * (p * q) = 1 →
      expv N p q z f k = c) :
    Anticoherent N t fun a : Fin (N + 1) => (S N a : ℂ) * f a := by
  constructor
  · obtain ⟨i, hi, hfi⟩ := hne
    intro h0
    have := congrFun h0 ⟨i, by omega⟩
    simp only [Pi.zero_apply] at this
    exact hfi ((mul_eq_zero.mp this).resolve_left (by exact_mod_cast (S_pos (N := N) i).ne'))
  · intro k h1 h2
    obtain ⟨c, hc⟩ := h k h1 h2
    refine ⟨c, fun x y z hu => ?_⟩
    rw [expect_eq x y z hf k]
    refine hc _ _ _ ?_
    have hu' : (x : ℂ) ^ 2 + (y : ℂ) ^ 2 + (z : ℂ) ^ 2 = 1 := by exact_mod_cast hu
    linear_combination hu' - (y : ℂ) ^ 2 * Complex.I_sq

/-- Antipodal pair. -/
def f2 : ℕ → ℂ := fun i => if i = 1 then 1 else 0

/-- Octahedron `x y⁵ - x⁵ y`. -/
def f6 : ℕ → ℂ := fun i => if i = 1 then 1 else if i = 5 then -1 else 0

/-- Icosahedron `x y (y¹⁰ + 11 x⁵ y⁵ - x¹⁰)`. -/
def f12 : ℕ → ℂ := fun i => if i = 1 then 1 else if i = 6 then 11 else if i = 11 then -1 else 0

/-- Tetrahedron `2√2 x y³ + x⁴`. -/
noncomputable def f4 : ℕ → ℂ := fun i => if i = 1 then 2 * ((√2 : ℝ) : ℂ) else if i = 4 then 1 else 0

theorem example_one : ∃ ψ, Anticoherent 2 1 ψ := by
  refine ⟨_, anticoherent_of_expv (f := f2) (fun i hi => ?_) ⟨1, by norm_num, by simp [f2]⟩ ?_⟩
  · simp [f2]; omega
  · intro k h1 h2
    obtain rfl : k = 1 := by omega
    refine ⟨0, fun p q z _ => ?_⟩
    simp [expv, Fin.sum_univ_succ, stp, f2]

theorem example_three : ∃ ψ, Anticoherent 6 3 ψ := by
  refine ⟨_, anticoherent_of_expv (f := f6) (fun i hi => ?_) ⟨1, by norm_num, by simp [f6]⟩ ?_⟩
  · simp only [f6]; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  · intro k h1 h2
    interval_cases k
    · refine ⟨0, fun p q z _ => ?_⟩
      simp [expv, Fin.sum_univ_succ, stp, f6, Nat.factorial]; ring
    · refine ⟨960, fun p q z h => ?_⟩
      simp [expv, Fin.sum_univ_succ, stp, f6, Nat.factorial]
      linear_combination 960 * h
    · refine ⟨0, fun p q z _ => ?_⟩
      simp [expv, Fin.sum_univ_succ, stp, f6, Nat.factorial]; ring

theorem example_two : ∃ ψ, Anticoherent 4 2 ψ := by
  have h2 : ((√2 : ℝ) : ℂ) * ((√2 : ℝ) : ℂ) = 2 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; simp
  have h3 : conj (2 : ℂ) = 2 := by exact_mod_cast Complex.conj_ofReal 2
  refine ⟨_, anticoherent_of_expv (f := f4) (fun i hi => ?_) ⟨4, le_rfl, by simp [f4]⟩ ?_⟩
  · simp only [f4]; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  · intro k h1 h2'
    interval_cases k
    · refine ⟨0, fun p q z _ => ?_⟩
      simp [expv, Fin.sum_univ_succ, stp, f4, Nat.factorial, Complex.conj_ofReal, h3]
      linear_combination (-24 * z) * h2
    · refine ⟨144, fun p q z h => ?_⟩
      simp [expv, Fin.sum_univ_succ, stp, f4, Nat.factorial, Complex.conj_ofReal, h3]
      linear_combination 144 * h + (24 * z ^ 2 + 240 * (p * q)) * h2

end AC
