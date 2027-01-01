module

public import Susceptibility.Graph.Excursion
public import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup

/-!
A factorial majorant from the Takács recurrence. The estimate here is
coarser than the ratio bounds used in the paper. It suffices to establish
summability of the series defining Ψ without an extra hypothesis.
-/

@[expose] public section
noncomputable section
namespace Susceptibility.Graph

def envelope (k : ℕ) : ℝ := (1/8) * (7/8 : ℝ)^k * k.factorial

theorem envelope_pos (k : ℕ) : 0 < envelope k := by
  have := Nat.factorial_pos k
  unfold envelope
  positivity

theorem envelope_product (i j : ℕ) :
    envelope i * envelope j ≤ (1/8) * envelope (i+j) := by
  have hf : (i.factorial : ℝ) * (j.factorial : ℝ) ≤ ((i+j).factorial : ℝ) := by
    exact_mod_cast Nat.le_of_dvd (Nat.factorial_pos _) (Nat.factorial_mul_factorial_dvd_factorial_add i j)
  unfold envelope
  rw [pow_add]
  have h := mul_le_mul_of_nonneg_left hf
    (show 0 ≤ (1/8 : ℝ)^2 * (7/8)^i * (7/8)^j by positivity)
  linarith

theorem takacs_le (k : ℕ) : takacs (k+1) ≤ envelope k := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    cases k with
    | zero => norm_num [takacs_one, envelope]
    | succ k =>
      rw [takacs_rec (by omega : 0 < k+1+1), Nat.add_sub_cancel]
      have hsum : ∑ j ∈ Finset.Icc 1 (k+1), takacs j * takacs (k+1+1-j) ≤
          (k+1 : ℝ) * ((1/8) * envelope k) := by
        have hprod : ∀ j ∈ Finset.Icc 1 (k+1), takacs j * takacs (k+1+1-j) ≤
            (1/8) * envelope k := by
          intro j hj
          obtain ⟨hl, hu⟩ := Finset.mem_Icc.mp hj
          have h1 := ih (j-1) (by omega)
          have h2 := ih (k+1-j) (by omega)
          rw [show j-1+1 = j by omega] at h1
          rw [show k+1-j+1 = k+1+1-j by omega] at h2
          have h3 := envelope_product (j-1) (k+1-j)
          rw [show j-1+(k+1-j) = k by omega] at h3
          exact (mul_le_mul h1 h2 (takacs_pos (by omega)).le (envelope_pos _).le).trans h3
        have hs := Finset.sum_le_sum hprod
        simpa [Nat.card_Icc] using hs
      have hrec : envelope (k+1) = ((k : ℝ)+1) * (7/8) * envelope k := by
        unfold envelope
        rw [Nat.factorial_succ, pow_succ]
        push_cast
        ring
      rw [hrec]
      push_cast
      have hk := ih k (by omega)
      have hk' := mul_le_mul_of_nonneg_left hk
        (show 0 ≤ (3 * ((k : ℝ) + 1 + 1) - 4) / 4 by linarith [Nat.cast_nonneg (α := ℝ) k])
      linarith [envelope_pos k]

theorem factorial_growth (m k : ℕ) (h : 2*k ≤ m) :
    m.factorial * 3^k * k.factorial ≤ (m+k).factorial := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Nat.factorial_succ, ← Nat.add_assoc, Nat.factorial_succ]
    calc
      _ = (3*(k+1)) * (m.factorial * 3^k * k.factorial) := by ring
      _ ≤ _ := Nat.mul_le_mul (by omega) (ih (by omega))

theorem gamma_lower (m k : ℕ) (h : 2*k ≤ m) :
    (m.factorial : ℝ) * 3^k * k.factorial ≤ Real.Gamma ((3 * ((m : ℝ)+1) - 1) / 2) := by
  have hr : 2*(k : ℝ) ≤ m := by exact_mod_cast h
  have hf : (m.factorial : ℝ) * 3^k * k.factorial ≤ ((m+k).factorial : ℝ) := by
    exact_mod_cast factorial_growth m k h
  refine hf.trans ?_
  rw [← Real.Gamma_nat_eq_factorial, Nat.cast_add]
  by_cases hm : m = 0
  · have hk : k = 0 := by omega
    subst m k
    norm_num
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast Nat.pos_of_ne_zero hm
  exact Real.Gamma_strictMonoOn_Ici.monotoneOn
    (by rw [Set.mem_Ici]; linarith [Nat.cast_nonneg (α := ℝ) k])
    (by rw [Set.mem_Ici]; linarith) (by linarith)

theorem weight_bound (m k : ℕ) (h : 2*k ≤ m) :
    weight (m+1) ≤ Real.sqrt Real.pi / 2 * (7/8 : ℝ)^m / (6^k * k.factorial) := by
  have hr : 2*(k : ℝ) ≤ m := by exact_mod_cast h
  have h2 : (2 : ℝ) ^ (-((m : ℝ)+1) / 2) ≤ (2^k)⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  unfold weight
  rw [ite_eq_right (Nat.succ_ne_zero m), Nat.cast_add, Nat.cast_one]
  have h1 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 4 * Real.sqrt Real.pi by positivity)
  have h3 := mul_le_mul h1 (takacs_le m) (takacs_pos (Nat.succ_pos m)).le (by positivity)
  have hm := Nat.factorial_pos m
  have hk := Nat.factorial_pos k
  refine (div_le_div₀ (by have := envelope_pos m; positivity) h3 (by positivity)
    (gamma_lower m k h)).trans_eq ?_
  unfold envelope
  rw [show (6 : ℝ) ^ k = 2^k * 3^k by rw [← mul_pow]; norm_num]
  field_simp
  ring

def multiplier (t : ℝ) (i : ℕ) := Real.sqrt Real.pi / 2 * t * ((7/8 : ℝ) * t)^i
def exponent (t : ℝ) := ((7/8 : ℝ) * t)^2 / 6

theorem pair_bound {t : ℝ} (ht : 0 ≤ t) (i k : ℕ) :
    weight (2*k+i+1) * t^(2*k+i+1) ≤
      multiplier t i * (exponent t ^ k / k.factorial) := by
  refine (mul_le_mul_of_nonneg_right (weight_bound (2*k+i) k (by omega))
    (pow_nonneg ht _)).trans_eq ?_
  unfold multiplier exponent
  rw [div_pow (((7/8 : ℝ) * t)^2) 6 k, ← pow_mul]
  simp only [pow_add, mul_pow, pow_one]
  field_simp

theorem pair_sum {t : ℝ} (ht : 0 ≤ t) (i : ℕ) :
    Summable (fun k : ℕ => weight (2*k+i+1) * t^(2*k+i+1)) :=
  Summable.of_nonneg_of_le (fun _ => mul_nonneg (weight_pos _).le (pow_nonneg ht _))
    (pair_bound ht i) ((Real.summable_pow_div_factorial (exponent t)).mul_left (multiplier t i))

theorem series_summable {t : ℝ} (ht : 0 ≤ t) : Summable (fun n => weight n * t^n) := by
  apply (summable_nat_add_iff 1).mp
  exact Summable.even_add_odd (pair_sum ht 0) (pair_sum ht 1)

theorem pair_upper {t : ℝ} (ht : 0 ≤ t) (i : ℕ) :
    (∑' k : ℕ, weight (2*k+i+1) * t^(2*k+i+1)) ≤
      multiplier t i * Real.exp (exponent t) := by
  refine ((pair_sum ht i).tsum_le_tsum (pair_bound ht i)
    ((Real.summable_pow_div_factorial (exponent t)).mul_left (multiplier t i))).trans_eq ?_
  rw [tsum_mul_left, Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]

theorem psi_upper {t : ℝ} (ht : 0 ≤ t) :
    psi t ≤ 1 + (multiplier t 0 + multiplier t 1) * Real.exp (exponent t) := by
  have H := (series_summable ht).sum_add_tsum_nat_add 1
  have he := HasSum.even_add_odd (f := fun n => weight (n+1) * t^(n+1))
    (pair_sum ht 0).hasSum (pair_sum ht 1).hasSum
  unfold psi
  rw [← H, he.tsum_eq, Finset.sum_range_one, show weight 0 = 1 by simp [weight],
    pow_zero, mul_one, add_mul]
  exact add_le_add le_rfl (add_le_add (pair_upper ht 0) (pair_upper ht 1))

end Susceptibility.Graph
