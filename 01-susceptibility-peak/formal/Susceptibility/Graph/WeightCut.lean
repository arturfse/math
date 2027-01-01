module

public import Susceptibility.Graph.Growth

/-!
The large-index cutoff for W_j = 64^j w_j. Bounds on the last two
retained coefficients use only the gamma recurrence and the ratio
estimate. No tables of approximate weights are needed for this step.
-/

@[expose] public section
noncomputable section
namespace Susceptibility.Graph

def normalizer (k : ℕ) := (24:ℝ)^k * k.factorial
def allowanceK (k : ℕ) := 1/2 + 1/(2*((k:ℝ)+1))

theorem normalizer_pos (k : ℕ) : 0 < normalizer k := by
  have := Nat.factorial_pos k
  unfold normalizer
  positivity

theorem normalizer_step (k : ℕ) :
    normalizer (k+1) = normalizer k * 24 * ((k:ℝ)+1) := by
  unfold normalizer
  rw [pow_succ, Nat.factorial_succ]
  push_cast
  ring

theorem even_adjust (k : ℕ) :
    24*((k:ℝ)+1)*allowanceK (k+1) ≤
      12*(2*k+2-2/(2*k+2+2 : ℝ))*allowanceK k := by
  unfold allowanceK
  push_cast
  field_simp
  apply sub_nonneg.mp
  ring_nf
  positivity

theorem even_majorant (k : ℕ) :
    normalizer k * allowanceK k * weight (2*k+2) ≤ 5/24 := by
  induction k with
  | zero => norm_num [normalizer, allowanceK, weight_two]
  | succ k ih =>
    have H := weight_two_reverse (show 2 ≤ 2*k+2 by omega)
    push_cast at H
    have H' := mul_le_mul_of_nonneg_right (even_adjust k) (weight_pos (2*k+2+2)).le
    have hy := mul_le_mul_of_nonneg_right H
      (show 0 ≤ allowanceK k by unfold allowanceK; positivity)
    have h : 24*((k:ℝ)+1)*allowanceK (k+1)*weight (2*k+2+2) ≤
        allowanceK k*weight (2*k+2) := by linarith
    rw [normalizer_step, show 2*(k+1)+2 = 2*k+2+2 by omega]
    exact le_trans (by linarith [mul_le_mul_of_nonneg_left h (normalizer_pos k).le] :
      _ ≤ normalizer k * allowanceK k * weight (2*k+2)) ih

theorem odd_majorant (k : ℕ) : normalizer k * weight (2*k+3) ≤ 5/64 := by
  induction k with
  | zero =>
    have hs : areaMean ≤ 1 := by nlinarith [area_mean_sq, Real.pi_lt_four]
    norm_num [normalizer, weight_three]
    linarith
  | succ k ih =>
    have H := weight_two_reverse (show 2 ≤ 2*k+3 by omega)
    push_cast at H
    have h : 2*(k:ℝ)+2 ≤ 2*k+3-2/(2*k+3+2 : ℝ) := by
      rw [le_sub_iff_add_le]
      have h' : (2:ℝ)/(2*k+3+2) ≤ 1 := by
        rw [div_le_iff₀ (by positivity)]
        linarith [Nat.cast_nonneg (α := ℝ) k]
      linarith
    have h' := (mul_le_mul_of_nonneg_right h (weight_pos (2*k+3+2)).le).trans H
    rw [normalizer_step, show 2*(k+1)+3 = 2*k+3+2 by omega]
    linarith [mul_le_mul_of_nonneg_left h' (normalizer_pos k).le]

theorem even_cut_arithmetic :
    (10:ℕ)*64^900 ≤ (5*10^9)*24*24^449*Nat.factorial 449 := by decide +kernel

theorem odd_cut_arithmetic :
    (5:ℕ)*64^899 ≤ (5*10^9)*64*24^448*Nat.factorial 448 := by decide +kernel

set_option exponentiation.threshold 3000 in
theorem even_cut : weight 900 * 64^900 ≤ 5*10^9 := by
  have H := even_majorant 449
  have he : 1/2 ≤ allowanceK 449 := le_add_of_nonneg_right (by positivity)
  have he' : normalizer 449 * (1/2) * weight 900 ≤ 5/24 :=
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left he (normalizer_pos _).le) (weight_pos 900).le).trans H
  have hc : (10:ℝ)*64^900 ≤ (5*10^9)*24*normalizer 449 := by
    unfold normalizer
    have hc := (Nat.cast_le (α := ℝ)).mpr even_cut_arithmetic
    push_cast only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at hc
    simpa only [mul_assoc] using hc
  have h1 := mul_le_mul_of_nonneg_left hc (weight_pos 900).le
  linarith

set_option exponentiation.threshold 3000 in
theorem odd_cut : weight 899 * 64^899 ≤ 5*10^9 := by
  have H : normalizer 448 * weight 899 ≤ 5/64 := odd_majorant 448
  have hc : (5:ℝ)*64^899 ≤ (5*10^9)*64*normalizer 448 := by
    unfold normalizer
    have hc := (Nat.cast_le (α := ℝ)).mpr odd_cut_arithmetic
    push_cast only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at hc
    simpa only [mul_assoc] using hc
  have h1 := mul_le_mul_of_nonneg_left hc (weight_pos 899).le
  linarith

theorem spatial_weight_step {j : ℕ} (hj : 899 ≤ j) :
    weight (j+2)*64^(j+2) ≤ (1/2)*(weight j*64^j) := by
  have h := weight_two_reverse (show 2 ≤ j by omega)
  have hj' : (899:ℝ) ≤ j := by exact_mod_cast hj
  have h0 : 2/((j:ℝ)+2) ≤ 1 := by rw [div_le_iff₀ (by positivity)]; linarith
  have h1 : 898 ≤ (j:ℝ)-2/(j+2) := by linarith
  have h2 := (mul_le_mul_of_nonneg_right h1 (weight_pos _).le).trans h
  have h3 : weight (j+2)*64^2 ≤ (1/2)*weight j := by linarith [weight_pos (j+2)]
  rw [pow_add]
  linarith [mul_le_mul_of_nonneg_right h3 (show (0:ℝ) ≤ 64^j by positivity)]

def cutoffSeries (u : ℝ) := ∑ k ∈ Finset.range 901, weight k * (64*u^3)^k

set_option exponentiation.threshold 3000 in
theorem omitted_bound :
    (∑' j : ℕ, weight (j+901)*64^(j+901)) ≤ 10^10 := by
  let f := fun j : ℕ => weight (j+899) * 64^(j+899)
  have hs : Summable f := (summable_nat_add_iff 899).mpr
    (series_summable (show (0:ℝ) ≤ 64 by norm_num))
  have hi := ((summable_nat_add_iff 2).mpr hs).tsum_le_tsum
    (fun j => ?_) (hs.mul_left (1/2 : ℝ))
  · have he := hs.sum_add_tsum_nat_add 2
    rw [tsum_mul_left] at hi
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at he
    change f 0 + f 1 + _ = _ at he
    change (∑' j : ℕ, f (j+2)) ≤ _ at hi
    have h0 : f 0 ≤ 5*10^9 := odd_cut
    have h1 : f 1 ≤ 5*10^9 := even_cut
    have h2 : (∑' j : ℕ, f (j+2)) ≤ 10^10 := by linarith
    simpa only [f, Nat.add_assoc, show (2+899:ℕ) = 901 by rfl] using h2
  · unfold f
    rw [show j+2+899 = j+899+2 by omega]
    exact spatial_weight_step (by omega)

theorem cutoff_error {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1) :
    0 ≤ psi (64*u^3) - cutoffSeries u ∧
    psi (64*u^3) - cutoffSeries u ≤ 10^10*u^2703 := by
  let f := fun j : ℕ => weight (j+901) * (64*u^3)^(j+901)
  let g := fun j : ℕ => weight (j+901) * 64^(j+901)
  have ht : 0 ≤ 64*u^3 := by positivity
  have he : psi (64*u^3) - cutoffSeries u = ∑' j, f j := by
    have H := (series_summable ht).sum_add_tsum_nat_add 901
    exact sub_eq_of_eq_add (by rw [add_comm]; exact H.symm)
  rw [he]
  refine ⟨tsum_nonneg (fun _ => mul_nonneg (weight_pos _).le (pow_nonneg ht _)), ?_⟩
  have hf : Summable f := (summable_nat_add_iff 901).mpr (series_summable ht)
  have hg : Summable g := (summable_nat_add_iff 901).mpr
    (series_summable (show (0:ℝ) ≤ 64 by norm_num))
  refine le_trans ?_ (mul_le_mul_of_nonneg_right omitted_bound (pow_nonneg hu 2703))
  rw [← tsum_mul_right]
  refine hf.tsum_le_tsum (fun j => ?_) (hg.mul_right (u^2703))
  unfold f
  rw [mul_pow, ← pow_mul, ← mul_assoc]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hu hu' (by omega))
    (mul_nonneg (weight_pos _).le (by positivity))

end Susceptibility.Graph
