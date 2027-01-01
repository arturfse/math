module

public import Susceptibility.Graph.Jensen

/-!
Sharp upper bound on the consecutive Takács ratios in §3. Normalize by
(3/4)^k k! so the factorials in a convolution give a binomial coefficient.
-/

@[expose] public section
noncomputable section
open Finset
namespace Susceptibility.Graph

def scaleK (k : ℕ) := (3/4 : ℝ)^k * k.factorial
def normalK (k : ℕ) := takacs (k+1) / scaleK k
def RatioBound (k : ℕ) : Prop :=
  takacs (k+1) ≤ (3*(k:ℝ)/4 + 5/(8*(k+1))) * takacs k

theorem scaleK_pos (k : ℕ) : 0 < scaleK k := by
  have := Nat.factorial_pos k
  unfold scaleK
  positivity

theorem scaleK_succ (k : ℕ) : scaleK (k+1) = 3*((k:ℝ)+1)/4 * scaleK k := by
  unfold scaleK
  rw [pow_succ, Nat.factorial_succ]
  push_cast
  ring

theorem normalK_pos (k : ℕ) : 0 < normalK k :=
  div_pos (takacs_pos (by omega)) (scaleK_pos k)

theorem normalK_one : normalK 1 = 5/48 := by
  norm_num [normalK, scaleK, takacs_two]

theorem normalK_mono {i j : ℕ} (hi : 1 ≤ i) (hij : i ≤ j) :
    normalK i ≤ normalK j := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j hj ih =>
    refine ih.trans ?_
    unfold normalK
    rw [scaleK_succ, div_le_div_iff₀ (scaleK_pos j)
      (mul_pos (by positivity) (scaleK_pos j))]
    linarith [mul_le_mul_of_nonneg_right (takacs_lower (show 1 ≤ j by omega)) (scaleK_pos j).le]

def reserve (k : ℕ) : ℝ := 7/12 + 5/(6*((k:ℝ)+1))

theorem reserve_growth {k : ℕ} (hk : 1 ≤ k) :
    (3*((k:ℝ)+1)/4 + 5/(8*((k:ℝ)+2))) * reserve (k+1) ≤
      (3*((k:ℝ)+1)/4) * reserve k := by
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  unfold reserve
  push_cast
  field_simp
  nlinarith [Nat.cast_nonneg (α := ℝ) k]

theorem reserve_bound {k : ℕ} (hk : 1 ≤ k)
    (ih : ∀ i, 1 ≤ i → i ≤ k → RatioBound i) :
    normalK k * reserve k ≤ 5/48 := by
  induction k, hk using Nat.le_induction with
  | base => norm_num [normalK_one, reserve]
  | succ k hk h =>
    refine le_trans ?_ (h fun i hi hi' => ih i hi (by omega))
    have ht := ih (k+1) (by omega) le_rfl
    unfold RatioBound at ht
    push_cast at ht
    rw [show (k : ℝ)+1+1 = k+2 by ring] at ht
    have hr : 0 ≤ reserve (k+1) := by unfold reserve; positivity
    have hl := mul_le_mul_of_nonneg_right ht hr
    have hu := mul_le_mul_of_nonneg_right (reserve_growth hk)
      (takacs_pos (show 0 < k+1 by omega)).le
    unfold normalK
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, scaleK_succ,
      div_le_div_iff₀ (mul_pos (by positivity) (scaleK_pos k)) (scaleK_pos k)]
    rw [← mul_assoc _ _ (scaleK k)]
    apply mul_le_mul_of_nonneg_right _ (scaleK_pos k).le
    linarith

theorem normalK_upper {k : ℕ} (hk : 1 ≤ k)
    (ih : ∀ i, 1 ≤ i → i ≤ k → RatioBound i) :
    normalK k ≤ 5/28 := by
  have hp := mul_nonneg (normalK_pos k).le
    (show (0 : ℝ) ≤ 5/(6*((k:ℝ)+1)) by positivity)
  have H := reserve_bound hk ih
  unfold reserve at H
  linarith

theorem binom_two {n k : ℕ} (hl : 2 ≤ k) (hu : k+2 ≤ n) :
    (n : ℝ) * (n-1 : ℝ) ≤ 2 * (n.choose k : ℝ) := by
  have left : ∀ j, 2 ≤ j → j ≤ n/2 → n.choose 2 ≤ n.choose j := by
    intro j hj
    induction j, hj using Nat.le_induction with
    | base => intros; exact le_rfl
    | succ j _ ih =>
      intro h'
      exact (ih (by omega)).trans (Nat.choose_le_succ_of_lt_half_left (by omega))
  have h : n.choose 2 ≤ n.choose k := by
    by_cases hk : k ≤ n/2
    · exact left k hl hk
    · rw [← Nat.choose_symm (show k ≤ n by omega)]
      exact left _ (by omega) (by omega)
  have h' : (n : ℝ) * (n-1 : ℝ) = 2 * (n.choose 2 : ℝ) := by
    have H := Nat.choose_mul_factorial_mul_factorial (show 2 ≤ n by omega)
    rw [show n.factorial = n * (n-1) * (n-2).factorial by
      nth_rw 1 [show n = (n-2)+1+1 by omega]
      rw [Nat.factorial_succ, Nat.factorial_succ,
        show n-2+1+1 = n by omega, show n-2+1 = n-1 by omega, mul_assoc]] at H
    have hh := Nat.eq_of_mul_eq_mul_right (Nat.factorial_pos _) H
    norm_num at hh
    rw [← Nat.cast_one, ← Nat.cast_sub (show 1 ≤ n by omega), mul_comm 2]
    exact_mod_cast hh.symm
  rw [h']
  gcongr

theorem scaleK_product {i n : ℕ} (hi : i ≤ n) :
    (n.choose i : ℝ) * scaleK i * scaleK (n-i) = scaleK n := by
  have H : (n.choose i : ℝ) * i.factorial * (n-i).factorial = n.factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hi
  unfold scaleK
  calc
    _ = (3/4 : ℝ)^(i+(n-i)) * ((n.choose i : ℝ) * i.factorial * (n-i).factorial) := by
      rw [pow_add]
      ring
    _ = _ := by rw [H, Nat.add_sub_of_le hi]

theorem convolution_choice {i n : ℕ} (hi : i < n) :
    (n.choose i : ℝ) * takacs (i+1) * takacs (n-i+1) ≤ normalK i * takacs (n+1) := by
  have hs : ∀ k, normalK k * scaleK k = takacs (k+1) := fun k =>
    div_mul_cancel₀ _ (scaleK_pos k).ne'
  calc
    _ = normalK i * normalK (n-i) * scaleK n := by
      rw [← hs i, ← hs (n-i), ← scaleK_product hi.le]
      ring
    _ ≤ normalK i * normalK n * scaleK n := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (normalK_mono (by omega) (by omega)) (normalK_pos _).le)
        (scaleK_pos _).le
    _ = _ := by rw [mul_assoc, hs]

theorem convolution_edge {n : ℕ} (hn : 3 ≤ n) :
    takacs 2 * takacs n ≤ 5/(48*(n : ℝ)) * takacs (n+1) := by
  have H := convolution_choice (show 1 < n by omega)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ n), normalK_one, Nat.choose_one_right] at H
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  linarith

theorem convolution_middle {i n : ℕ} (hi : 3 ≤ i) (hu : i < n)
    (ih : ∀ j, 1 ≤ j → j ≤ n → RatioBound j) :
    takacs i * takacs (n+2-i) ≤ 5/(14*(n : ℝ)*(n-1 : ℝ)) * takacs (n+1) := by
  have hn : (3 : ℝ) ≤ n := by exact_mod_cast (show 3 ≤ n by omega)
  have hc := normalK_upper (show 1 ≤ i-1 by omega) (fun j hj hj' => ih j hj (by omega))
  have hs := (convolution_choice (show i-1 < n by omega)).trans
    (mul_le_mul_of_nonneg_right hc (takacs_pos (by omega)).le)
  rw [show i-1+1 = i by omega, show n-(i-1)+1 = n+2-i by omega] at hs
  have hh := binom_two (show 2 ≤ i-1 by omega) (show (i-1)+2 ≤ n by omega)
  have H := mul_le_mul_of_nonneg_right hh
    (mul_pos (takacs_pos (show 0 < i by omega)) (takacs_pos (show 0 < n+2-i by omega))).le
  have hh' : 0 < (n : ℝ)-1 := by linarith
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  linarith

theorem convolution_aggregate {x : ℝ} (hx : 3 ≤ x) :
    2*(5/(48*x))+(x-3)*(5/(14*x*(x-1))) ≤ 5/(8*(x+2)) := by
  have h : 0 < x-1 := by linarith
  field_simp
  nlinarith [sq_nonneg (x-4)]

theorem sum_Icc_peel {a b : ℕ} (hab : a ≤ b) (f : ℕ → ℝ) :
    ∑ i ∈ Icc a (b+1), f i = f a + (∑ i ∈ Icc (a+1) b, f i) + f (b+1) := by
  rw [sum_Icc_succ_top (by omega)]
  have he : Icc a b = insert a (Icc (a+1) b) := by
    ext i
    simp only [mem_insert, mem_Icc]
    omega
  rw [he, sum_insert (by simp)]

theorem convolution_bound {n : ℕ} (hn : 3 ≤ n)
    (ih : ∀ j, 1 ≤ j → j ≤ n → RatioBound j) :
    ∑ i ∈ Icc 2 n, takacs i * takacs (n+2-i) ≤
      5/(8*((n : ℝ)+2)) * takacs (n+1) := by
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  let c := 5/(14*(n : ℝ)*(n-1 : ℝ))
  have hi : ∑ i ∈ Icc 3 (n-1), takacs i * takacs (n+2-i) ≤
      ((n : ℝ)-3)*(c * takacs (n+1)) := by
    have H := sum_le_sum (s := Icc 3 (n-1)) (fun i hi =>
      convolution_middle (mem_Icc.mp hi).1
        (show i < n by have := mem_Icc.mp hi; omega) ih)
    rw [sum_const, Nat.card_Icc, nsmul_eq_mul, show n-1+1-3 = n-3 by omega,
      Nat.cast_sub hn, Nat.cast_ofNat] at H
    exact H
  have he := sum_Icc_peel (show 2 ≤ n-1 by omega) (fun i => takacs i * takacs (n+2-i))
  rw [show n-1+1 = n by omega, show n+2-n = 2 by omega, Nat.add_sub_cancel] at he
  rw [he]
  have ha := mul_le_mul_of_nonneg_right (convolution_aggregate hn') (takacs_pos (by omega :
    0 < n+1)).le
  unfold c at hi
  linarith [convolution_edge hn]

theorem takacs_four : takacs 4 = 1105/4096 := by
  rw [takacs_rec (by decide : 0 < 4)]
  rw [show Icc 1 (4-1 : ℕ) = {1,2,3} by decide]
  norm_num [takacs_three, takacs_two, takacs_one]

theorem ratio_upper {k : ℕ} (hk : 1 ≤ k) : RatioBound k := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    by_cases h : k ≤ 3
    · have he : k = 1 ∨ k = 2 ∨ k = 3 := by omega
      rcases he with rfl|rfl|rfl <;>
        norm_num [RatioBound, takacs_one, takacs_two, takacs_three, takacs_four]
    obtain ⟨n,rfl⟩ : ∃ n, k=n+1 := ⟨k-1, by omega⟩
    have H := convolution_bound (show 3 ≤ n by omega) (fun j hj hj' => ih j (by omega) hj)
    unfold RatioBound
    rw [takacs_rec (by omega : 0 < n+1+1), Nat.add_sub_cancel,
      sum_Icc_peel (show 1 ≤ n by omega), Nat.add_sub_cancel,
      show n+1+1-(n+1) = 1 by omega, takacs_one]
    push_cast
    rw [show (n : ℝ)+1+1 = n+2 by ring]
    linarith

end Susceptibility.Graph
