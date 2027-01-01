module

public import Susceptibility.Graph.Machin
public import Susceptibility.Graph.TakacsData

/-!
Enclosures for the weights W_j. Even weights are rational, odd weights
are rational multiples of β. In both cases we keep the lower endpoint.
-/

@[expose] public section
noncomputable section
open Set
namespace Susceptibility.Graph.Seeds

def fac (n : ℕ) := Nat.rec (motive := fun _ => ℕ) 1 (fun i a => (i+1)*a) n
def oddProd (n : ℕ) := Nat.rec (motive := fun _ => ℕ) 1 (fun i a => (2*i+1)*a) n

theorem fac_eq (n : ℕ) : fac n = n.factorial := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.factorial_succ, ← ih]
    rfl

theorem oddProd_pos (n : ℕ) : 0 < oddProd n := by
  induction n with
  | zero => exact Nat.zero_lt_one
  | succ n ih => exact Nat.mul_pos (Nat.succ_pos _) ih

theorem gamma_half (n : ℕ) :
    Real.Gamma ((n:ℝ) + 1/2) = Real.sqrt Real.pi * oddProd n / 2^n := by
  induction n with
  | zero => norm_num [oddProd, Real.Gamma_one_half_eq]
  | succ n ih =>
    rw [Nat.cast_succ, add_right_comm, Real.Gamma_add_one (by positivity), ih,
      show oddProd (n+1) = (2*n+1)*oddProd n from rfl, pow_succ]
    push_cast
    ring

def num (j : ℕ) : ℕ :=
  if j = 0 then 1
  else if j%2 = 0 then 4*2^(5*(j/2)+(3*(j/2)-1))*ExactK.values j
  else 4*2^(5*(j/2)+3)*ExactK.values j

def den (j : ℕ) : ℕ :=
  if j%2 = 0 then oddProd (3*(j/2)-1) else fac (3*(j/2))

def scalar (j : ℕ) : ℝ := if j%2 = 0 then 1 else beta
def unit (j : ℕ) := if j%2 = 0 then scale else betaNat
def w (j : ℕ) : ℕ := num j * unit j / den j

theorem den_pos (j : ℕ) : 0 < den j := by
  unfold den
  split
  · exact oddProd_pos _
  · rw [fac_eq]
    exact Nat.factorial_pos _

theorem W_positive_index {j : ℕ} (hj : 0 < j) (hu : j < 901) :
    W j = 4 * Real.sqrt Real.pi * ((2:ℝ)^(-(j:ℝ)/2) * 2^(3*j)) *
      ExactK.values j / Real.Gamma ((3*(j:ℝ)-1)/2) := by
  rw [W, weight, ite_eq_right hj.ne', ExactK.correct j hj hu, pow_mul,
    show (2:ℝ)^3 = 8 by norm_num, show (64:ℝ)^j = 8^j*8^j by
      rw [← mul_pow]; norm_num]
  ring

theorem W_even (k : ℕ) (hk : 0 < k) (hu : 2*k < 901) :
    W (2*k) = (num (2*k):ℝ)*scalar (2*k) / den (2*k) := by
  have he : 2*k % 2 = 0 := by omega
  have hd : 2*k / 2 = k := by omega
  rw [W_positive_index (by omega) hu, num, ite_eq_right (by omega), ite_eq_left he, hd,
    den, ite_eq_left he, hd, scalar, ite_eq_left he]
  have hg : (3*((2*k:ℕ):ℝ)-1)/2 = (↑(3*k-1:ℕ):ℝ)+1/2 := by
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring
  have hp : (2:ℝ)^(-((2*k:ℕ):ℝ)/2) * 2^(3*(2*k)) = 2^(5*k) := by
    rw [show -((2*k:ℕ):ℝ)/2 = -(k:ℝ) by push_cast; ring, Real.rpow_neg (by norm_num),
      Real.rpow_natCast, show 3*(2*k)=k+5*k by omega, pow_add, inv_mul_cancel_left₀ (by positivity)]
  rw [hg, gamma_half, hp]
  push_cast
  rw [pow_add]
  field_simp

theorem W_odd (k : ℕ) (hu : 2*k+1 < 901) :
    W (2*k+1) = (num (2*k+1):ℝ)*scalar (2*k+1) / den (2*k+1) := by
  have he : (2*k+1) % 2 ≠ 0 := by omega
  have hd : (2*k+1) / 2 = k := by omega
  rw [W_positive_index (by omega) hu, num, ite_eq_right (by omega), ite_eq_right he, hd,
    den, ite_eq_right he, hd, scalar, ite_eq_right he, fac_eq]
  have hg : (3*((2*k+1:ℕ):ℝ)-1)/2 = (↑(3*k:ℕ):ℝ)+1 := by push_cast; ring
  have hp : (2:ℝ)^(-((2*k+1:ℕ):ℝ)/2) * 2^(3*(2*k+1)) =
      (Real.sqrt 2)⁻¹ * 2^(5*k+3) := by
    rw [show -((2*k+1:ℕ):ℝ)/2 = -(1/2 + (k:ℝ)) by push_cast; ring,
      Real.rpow_neg (by norm_num), Real.rpow_add (by norm_num),
      Real.rpow_natCast, show 3*(2*k+1)=k+(5*k+3) by omega,
      pow_add _ k, ← Real.sqrt_eq_rpow, mul_inv]
    field_simp
  rw [hg, Real.Gamma_nat_eq_factorial, hp, beta, Real.sqrt_div (by positivity)]
  push_cast
  ring

theorem W_exact (j : ℕ) (hu : j < 901) :
    W j = (num j:ℝ)*scalar j / den j := by
  by_cases hj : j = 0
  · subst j
    norm_num [W, weight, num, scalar, den, oddProd]
  by_cases h : j%2 = 0
  · obtain ⟨k,rfl⟩ : ∃ k, j = 2*k := ⟨j/2, by omega⟩
    exact W_even k (by omega) hu
  · obtain ⟨k,rfl⟩ : ∃ k, j = 2*k+1 := ⟨j/2, by omega⟩
    exact W_odd k hu

set_option exponentiation.threshold 300 in
theorem W_le (j : ℕ) : W j ≤ 2^280 := by
  have H := (series_summable (show (0:ℝ) ≤ 64 by norm_num)).le_tsum j
    (fun i _ => mul_nonneg (weight_pos i).le (by positivity))
  have hs := psi_spatial (show (0:ℝ) ≤ 1 by norm_num)
  simp only [one_pow, mul_one] at hs
  have he := pow_le_pow_left₀ (Real.exp_pos _).le exp_upper 171
  rw [← Real.exp_natCast_mul, Nat.cast_ofNat, mul_one] at he
  refine H.trans (hs.trans ?_)
  exact (mul_le_mul_of_nonneg_left
    ((Real.exp_le_exp.mpr (by norm_num : (512:ℝ)/3 ≤ 171)).trans he)
    (by positivity)).trans (by norm_num)

theorem unit_bounds (j : ℕ) :
    (scale:ℝ)*scalar j ∈ Icc (unit j:ℝ) ((unit j:ℝ)+2048) := by
  unfold unit scalar
  split
  · rw [mul_one]
    exact ⟨le_rfl, le_add_of_nonneg_right (by norm_num)⟩
  · exact beta_bounds

theorem scalar_ge (j : ℕ) : 1 ≤ scalar j := by
  unfold scalar
  split
  · exact le_rfl
  · exact beta_ge

theorem w_floor (j : ℕ) :
    (num j:ℝ) * unit j / den j ∈ Icc (w j:ℝ) ((w j:ℝ)+1) := by
  have hd : (0:ℝ) < den j := by exact_mod_cast den_pos j
  constructor
  · rw [le_div_iff₀ hd]
    exact_mod_cast Nat.div_mul_le_self (num j*unit j) (den j)
  · rw [div_le_iff₀ hd]
    exact_mod_cast (Nat.lt_div_mul_add (den_pos j)).le.trans_eq
      (show (num j*unit j/den j)*den j + den j = (w j+1)*den j by rw [add_mul, one_mul]; rfl)

set_option exponentiation.threshold 300 in
theorem w_accuracy (j : ℕ) (hu : j < 901) :
    (scale:ℝ)*W j ∈ Icc (w j:ℝ) ((w j:ℝ)+2^292) := by
  let r : ℝ := num j / (den j:ℝ)
  have hr : 0 ≤ r := by unfold r; positivity
  have he : W j = r * scalar j := by rw [W_exact j hu]; unfold r; ring
  have hb : r ≤ 2^280 :=
    (le_mul_of_one_le_right hr (scalar_ge j)).trans (he ▸ W_le j)
  obtain ⟨hl,hh⟩ := unit_bounds j
  have h := w_floor j
  rw [show (num j:ℝ) * unit j / den j = r*unit j by unfold r; ring] at h
  rw [he, ← mul_assoc, mul_comm (scale:ℝ), mul_assoc]
  constructor
  · exact h.1.trans (mul_le_mul_of_nonneg_left hl hr)
  · refine (mul_le_mul_of_nonneg_left hh hr).trans ?_
    have h1 : (1:ℝ)+2^280*2048 ≤ 2^292 := by norm_num
    linarith [h.2, mul_le_mul_of_nonneg_right hb (show (0:ℝ) ≤ 2048 by norm_num)]

theorem w_le (j : ℕ) (hu : j < 901) : w j ≤ 2^1600 := by
  have h := (w_accuracy j hu).1.trans (mul_le_mul_of_nonneg_left (W_le j)
    (Nat.cast_nonneg (α := ℝ) scale))
  have hs : scale * 2^280 = 2^1600 := by rw [scale, ← pow_add]
  exact le_trans (show w j ≤ scale * 2^280 by exact_mod_cast h) hs.le

end Susceptibility.Graph.Seeds
