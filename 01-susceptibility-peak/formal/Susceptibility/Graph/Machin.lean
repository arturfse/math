module

public import Susceptibility.Graph.SeedBounds
public import Mathlib.Analysis.SpecialFunctions.Complex.Arctan

/-!
Directed rounding for β = √(π/2). Machin's formula and alternating
series bracket the two arctangents with consecutive partial sums.
-/

@[expose] public section
noncomputable section
open Set Finset Filter Topology
namespace Susceptibility.Graph.Seeds

def total (f : ℕ → ℤ) (n : ℕ) :=
  Nat.rec (motive := fun _ => ℤ) 0 (fun i a => a + f i) n

theorem total_eq (f : ℕ → ℤ) (n : ℕ) : total f n = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    rw [sum_range_succ, ← ih]
    rfl

theorem floor_div (a : ℤ) (b : ℕ) (hb : 0 < b) :
    (a:ℝ) / b ∈ Icc ((a / (b:ℤ) : ℤ):ℝ) (((a / (b:ℤ) : ℤ):ℝ) + 1) := by
  have hp : (0:ℤ) < b := by exact_mod_cast hb
  have hp' : (0:ℝ) < b := by exact_mod_cast hb
  have hi := Int.emod_add_mul_ediv a b
  have hl := Int.emod_nonneg a hp.ne'
  have hu := Int.emod_lt_of_pos a hp
  constructor
  · rw [le_div_iff₀ hp']
    exact_mod_cast (show a/(b:ℤ)*(b:ℤ) ≤ a by linarith)
  · rw [div_le_iff₀ hp']
    exact_mod_cast (show a ≤ (a/(b:ℤ)+1)*(b:ℤ) by linarith)

def atanTerm (d n : ℕ) : ℝ := ((d:ℝ)⁻¹)^(2*n+1) / ↑(2*n+1)
def atanPiece (d n : ℕ) : ℤ :=
  ((-1)^n * (scale:ℤ)) / ((d^(2*n+1) * (2*n+1):ℕ):ℤ)

theorem atan_floor (d n : ℕ) (hd : 1 < d) :
    (scale:ℝ) * ((-1)^n * atanTerm d n) ∈
      Icc (atanPiece d n:ℝ) ((atanPiece d n:ℝ)+1) := by
  have h := floor_div ((-1)^n * (scale:ℤ)) (d^(2*n+1) * (2*n+1)) (by positivity)
  have he : (scale:ℝ) * ((-1)^n * atanTerm d n) =
      (((-1)^n * (scale:ℤ) : ℤ):ℝ) / ↑(d^(2*n+1) * (2*n+1) : ℕ) := by
    unfold atanTerm
    push_cast
    rw [inv_pow, div_mul_eq_div_div]
    ring
  rw [he]
  exact h

theorem atan_total (d n : ℕ) (hd : 1 < d) :
    (scale:ℝ) * (∑ i ∈ range n, (-1)^i * atanTerm d i) ∈
      Icc (total (atanPiece d) n:ℝ) ((total (atanPiece d) n:ℝ)+n) := by
  rw [total_eq, Int.cast_sum, mul_sum]
  constructor
  · exact sum_le_sum fun i _ => (atan_floor d i hd).1
  · exact (sum_le_sum (s := range n) fun i _ => (atan_floor d i hd).2).trans_eq
      (by simp [sum_add_distrib])

def atanLo (d : ℕ) := total (atanPiece d) 320
def atanHi (d : ℕ) := total (atanPiece d) 321 + 321

theorem atan_bounds (d : ℕ) (hd : 1 < d) :
    (scale:ℝ)*Real.arctan (d:ℝ)⁻¹ ∈ Icc (atanLo d:ℝ) (atanHi d:ℝ) := by
  have hd' : (1:ℝ) < d := by exact_mod_cast hd
  have hx := inv_lt_one_of_one_lt₀ hd'
  have ha : Antitone (atanTerm d) := by
    intro i j hij
    unfold atanTerm
    exact div_le_div₀ (by positivity) (pow_le_pow_of_le_one (by positivity) hx.le (by omega))
      (by positivity) (by exact_mod_cast (show 2*i+1 ≤ 2*j+1 by omega))
  have hs : HasSum (fun i => (-1)^i * atanTerm d i) (Real.arctan (d:ℝ)⁻¹) := by
    simp_rw [atanTerm, ← mul_div_assoc]
    exact Real.hasSum_arctan (by rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]; exact hx)
  constructor
  · exact (atan_total d (2*160) hd).1.trans (mul_le_mul_of_nonneg_left
      (ha.alternating_series_le_tendsto hs.tendsto_sum_nat 160) (by positivity))
  · have H := (mul_le_mul_of_nonneg_left
      (ha.tendsto_le_alternating_series hs.tendsto_sum_nat 160) (Nat.cast_nonneg (α := ℝ) scale))
      |>.trans (atan_total d (2*160+1) hd).2
    rw [atanHi, Int.cast_add, Int.cast_ofNat]
    rw [show 2*160+1 = (321:ℕ) by decide, Nat.cast_ofNat] at H
    exact H

def piLo := 16*atanLo 5 - 4*atanHi 239
def piHi := 16*atanHi 5 - 4*atanLo 239

theorem pi_bounds : (scale:ℝ)*Real.pi ∈ Icc (piLo:ℝ) (piHi:ℝ) := by
  have h := congrArg ((scale:ℝ) * ·) Real.four_mul_arctan_inv_5_sub_arctan_inv_239
  obtain ⟨hl,hu⟩ := atan_bounds 5 (by decide)
  obtain ⟨hl',hu'⟩ := atan_bounds 239 (by decide)
  unfold piLo piHi
  push_cast at *
  constructor <;> linarith

def beta : ℝ := Real.sqrt (Real.pi/2)
def betaNat : ℕ :=
  28684957777908649138979070967952142937710287945048857079380853643917589221683887136881321090565695000424148185213142146052640392305242516740302016803637805953795869993930449133813055855835077203292218430832469189313089396468360688785310266075702541134249735718245324588125459418285174254381372724717643207084012046477480572236464894527047550599914314171388785400213788674213260361880119989114171011

set_option maxHeartbeats 1500000 in
theorem root_test :
    2*(betaNat:ℤ)^2 ≤ (scale:ℤ)*piLo ∧
    (scale:ℤ)*piHi ≤ 2*((betaNat:ℤ)+2048)^2 := by decide +kernel

theorem beta_ge : 1 ≤ beta := by
  apply Real.one_le_sqrt.mpr
  linarith [Real.pi_gt_three]

theorem beta_bounds :
    (scale:ℝ)*beta ∈ Icc (betaNat:ℝ) ((betaNat:ℝ)+2048) := by
  have he : 2*((scale:ℝ)*beta)^2 = (scale:ℝ) * ((scale:ℝ)*Real.pi) := by
    rw [mul_pow, beta, Real.sq_sqrt (by positivity)]
    ring
  have hl : 2*(betaNat:ℝ)^2 ≤ (scale:ℝ)*piLo := by exact_mod_cast root_test.1
  have hu : (scale:ℝ)*piHi ≤ 2*((betaNat:ℝ)+2048)^2 := by exact_mod_cast root_test.2
  have hp := mul_le_mul_of_nonneg_left pi_bounds.1 (Nat.cast_nonneg (α := ℝ) scale)
  have hq := mul_le_mul_of_nonneg_left pi_bounds.2 (Nat.cast_nonneg (α := ℝ) scale)
  have hb : 0 ≤ beta := zero_le_one.trans beta_ge
  constructor <;> apply le_of_sq_le_sq _ (by positivity) <;> linarith

end Susceptibility.Graph.Seeds
