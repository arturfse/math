module

public import Susceptibility.Graph.Companion

/-!
The Takács recurrence in the normalization of a beta convolution.
The endpoint terms with K₀ cancel the term Kₙ of the recurrence.
-/

@[expose] public section
noncomputable section
open Finset
namespace Susceptibility.Graph.Volterra

def G (n : ℕ) := 2 * Real.sqrt 2 * (2:ℝ)^(-(n:ℝ)/2) * takacs n
def A (n : ℕ) := weight n / Real.sqrt (2*Real.pi)
def B (n : ℕ) := coeff n / Real.sqrt (2*Real.pi)

theorem gamma_A (n : ℕ) :
    A n * Real.Gamma (index n) = (index n - 1) * G n := by
  by_cases hn : n = 0
  · subst n
    norm_num [A, G, weight, index, takacs_zero, Real.Gamma_one_half_eq,
      Real.sqrt_mul (show (0:ℝ) ≤ 2 by norm_num)]
    field_simp
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]
  have he : 0 < (3*(n:ℝ)-1)/2 := by
    have H := index_gt (Nat.pos_of_ne_zero hn)
    unfold index at H
    linarith
  have hg : Real.Gamma (index n) =
      (3*(n:ℝ)-1)/2 * Real.Gamma ((3*(n:ℝ)-1)/2) := by
    rw [show index n = (3*(n:ℝ)-1)/2+1 by unfold index; ring, Real.Gamma_add_one he.ne']
  have hp := Real.Gamma_pos_of_pos he
  rw [A, weight, ite_eq_right hn, hg, Real.sqrt_mul (by norm_num)]
  generalize Real.Gamma ((3*(n:ℝ)-1)/2) = u at hp ⊢
  unfold index G
  field_simp
  rw [Real.sq_sqrt (by norm_num)]
  ring

theorem gamma_B (n : ℕ) : B n * Real.Gamma (index n) = G n := by
  have h : index n - 1 ≠ 0 := by
    cases n with
    | zero => norm_num [index]
    | succ n => linarith [index_gt (Nat.succ_pos n)]
  apply mul_left_cancel₀ h
  rw [← gamma_A]
  unfold B A
  rw [← coeff_eq n]
  ring

theorem takacs_all (n : ℕ) :
    ∑ i ∈ range (n+2), takacs i * takacs (n+1-i) =
      -(3*((n:ℝ)+1)-4)/4 * takacs n := by
  have he : Icc 1 (n+1-1) = Ico 1 (n+1) := by ext i; simp
  have h := takacs_rec (show 0 < n+1 by omega)
  rw [he, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one] at h
  rw [sum_range_succ, ← sum_range_add_sum_Ico _ (Nat.succ_pos n), sum_range_one,
    Nat.sub_self, Nat.sub_zero, takacs_zero]
  linarith

theorem G_sum (n : ℕ) :
    ∑ i ∈ range (n+2), G i * G (n+1-i) = -(index n-1)*G n := by
  let d := 4 * Real.sqrt 2 * (2:ℝ)^(-(n:ℝ)/2)
  have he (i : ℕ) (hi : i ∈ range (n+2)) :
      G i * G (n+1-i) = d * (takacs i * takacs (n+1-i)) := by
    have hu : i ≤ n+1 := by have := mem_range.mp hi; omega
    have hr : (2:ℝ)^(-(i:ℝ)/2) * 2^(-(↑(n+1-i:ℕ):ℝ)/2) =
        2^(-(n:ℝ)/2) / Real.sqrt 2 := by
      rw [← Real.rpow_add (by norm_num), Nat.cast_sub hu, Nat.cast_add, Nat.cast_one]
      rw [show -(i:ℝ)/2 + -((n:ℝ)+1-i)/2 = -(n:ℝ)/2 - 1/2 by ring,
        Real.rpow_sub (by norm_num), ← Real.sqrt_eq_rpow]
    unfold G d
    rw [mul_mul_mul_comm _ (takacs i), mul_mul_mul_comm (2 * Real.sqrt 2), hr]
    field_simp
    ring
  rw [sum_congr rfl he, ← mul_sum, takacs_all]
  unfold index G d
  ring

def fused (n : ℕ) :=
  ∑ i ∈ range (n+1), (index i-1) * G i * G (n-i)

theorem fused_zero : fused 0 = -1 := by
  norm_num [fused, index, G, takacs_zero]
  nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]

theorem fused_succ (n : ℕ) :
    fused (n+1) = -(index n / 2) * (A n * Real.Gamma (index n)) := by
  let f := fun i => (index i - 1) * G i * G (n+1-i)
  have he : 2*fused (n+1) = index n * (∑ i ∈ range (n+2), G i * G (n+1-i)) := by
    change 2 * (∑ i ∈ range (n+2), f i) = _
    rw [two_mul, ← sum_range_reflect f (n+2)]
    nth_rw 2 [sum_range_reflect]
    rw [← sum_add_distrib, mul_sum]
    refine sum_congr rfl fun i hi => ?_
    have hi' : i ≤ n+1 := by have := mem_range.mp hi; omega
    unfold f index
    rw [show n+2-1 = n+1 by omega, Nat.sub_sub_self hi', Nat.cast_sub hi']
    push_cast
    ring
  rw [G_sum] at he
  rw [gamma_A]
  linarith

end Susceptibility.Graph.Volterra
