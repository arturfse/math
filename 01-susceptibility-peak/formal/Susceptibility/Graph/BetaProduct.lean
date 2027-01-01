module

public import Susceptibility.Graph.TakacsSum
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta

/-!
The beta integral evaluates each term in the convolution of H and C.
All indices are positive, including the endpoint index 1/2.
-/

@[expose] public section
noncomputable section
open Set MeasureTheory Finset
namespace Susceptibility.Graph.Volterra

def betaKernel (a b s x : ℝ) := x^(a-1) * (s-x)^(b-1)

theorem beta_value {a b s : ℝ} (ha : 0 < a) (hb : 0 < b) (hs : 0 < s) :
    (∫ x in Ioo (0:ℝ) s, betaKernel a b s x) =
      s^(a+b-1)*(Real.Gamma a*Real.Gamma b/Real.Gamma (a+b)) := by
  apply Complex.ofReal_injective
  have h := Complex.betaIntegral_scaled (a:ℂ) (b:ℂ) hs
  rw [Complex.betaIntegral_eq_Gamma_mul_div _ _ ha hb, intervalIntegral.integral_of_le hs.le,
    integral_Ioc_eq_integral_Ioo, Complex.Gamma_ofReal, Complex.Gamma_ofReal,
    ← Complex.ofReal_add, Complex.Gamma_ofReal] at h
  rw [← integral_complex_ofReal, Complex.ofReal_mul, Complex.ofReal_cpow hs.le,
    Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_div, Complex.ofReal_mul, ← h]
  refine setIntegral_congr_fun measurableSet_Ioo fun x hx => ?_
  rw [betaKernel, Complex.ofReal_mul, Complex.ofReal_cpow hx.1.le, Complex.ofReal_cpow
    (sub_nonneg.mpr hx.2.le)]
  push_cast
  rfl

theorem beta_integrable {a b s : ℝ} (ha : 0 < a) (hb : 0 < b) (hs : 0 < s) :
    IntegrableOn (betaKernel a b s) (Ioo 0 s) := by
  by_contra he
  have hz := integral_undef he
  rw [beta_value ha hb hs] at hz
  have hp := Real.Gamma_pos_of_pos ha
  have hq := Real.Gamma_pos_of_pos hb
  have hr := Real.Gamma_pos_of_pos (add_pos ha hb)
  exact (ne_of_gt (by positivity)) hz

def leftTerm (x : ℝ) (i : ℕ) := A i * x^(index i - 1)
def rightTerm (x : ℝ) (i : ℕ) := B i * x^(index i - 1)
def product (s : ℝ) (i j : ℕ) (x : ℝ) := leftTerm x i * rightTerm (s-x) j

theorem product_eq (s : ℝ) (i j : ℕ) :
    product s i j = fun x => (A i*B j)*betaKernel (index i) (index j) s x := by
  funext x
  unfold product leftTerm rightTerm betaKernel
  ring

theorem product_integrable {s : ℝ} (hs : 0 < s) (i j : ℕ) :
    IntegrableOn (product s i j) (Ioo 0 s) := by
  rw [product_eq]
  exact (beta_integrable (index_pos i) (index_pos j) hs).const_mul _

def degree (n : ℕ) : ℝ := 3*(n:ℝ)/2
def diagonal (s : ℝ) (n : ℕ) (x : ℝ) :=
  ∑ i ∈ range (n+1), product s i (n-i) x

theorem product_value {s : ℝ} (hs : 0 < s) {n i : ℕ} (hi : i ≤ n) :
    (∫ x in Ioo (0:ℝ) s, product s i (n-i) x) =
      (index i-1) * G i * G (n-i) * (s^(degree n)/Real.Gamma (degree n+1)) := by
  have he : index i + index (n-i) = degree n+1 := by
    unfold index degree
    rw [Nat.cast_sub hi]
    ring
  rw [product_eq, integral_const_mul, beta_value (index_pos _) (index_pos _) hs,
    he, add_sub_cancel_right, ← gamma_A, ← gamma_B]
  ring

theorem diagonal_value {s : ℝ} (hs : 0 < s) (n : ℕ) :
    (∫ x in Ioo (0:ℝ) s, diagonal s n x) =
      fused n * (s^(degree n)/Real.Gamma (degree n+1)) := by
  unfold diagonal fused
  rw [integral_finsetSum _ (fun i _ => product_integrable hs i (n-i)), sum_mul]
  exact sum_congr rfl fun i hi => product_value hs (Nat.le_of_lt_succ (mem_range.mp hi))

def massTerm (x : ℝ) (n : ℕ) := A n / (index n+1) * x^(index n+1)
def mass (x : ℝ) := ∑' n, massTerm x n

theorem diagonal_zero {s : ℝ} (hs : 0 < s) :
    (∫ x in Ioo (0:ℝ) s, diagonal s 0 x) = -1 := by
  rw [diagonal_value hs, fused_zero]
  norm_num [degree]

theorem diagonal_succ {s : ℝ} (hs : 0 < s) (n : ℕ) :
    (∫ x in Ioo (0:ℝ) s, diagonal s (n+1) x) = -(1/2)*massTerm s n := by
  have hp := index_pos n
  have hg := Real.Gamma_pos_of_pos hp
  have he : degree (n+1) = index n + 1 := by
    unfold degree index
    push_cast
    ring
  rw [diagonal_value hs, fused_succ, he, Real.Gamma_add_one (by positivity),
    Real.Gamma_add_one hp.ne', massTerm]
  field_simp

theorem rpow_index {x : ℝ} (hx : 0 < x) (n : ℕ) :
    x^(index n - 1) = x^(-(1/2:ℝ)) * (x^(3/2:ℝ))^n := by
  rw [← Real.rpow_mul_natCast hx.le, ← Real.rpow_add hx]
  congr 1
  unfold index
  ring

theorem has_left {x : ℝ} (hx : 0 < x) : HasSum (leftTerm x) (H x) := by
  have ht := Real.rpow_nonneg hx.le (3/2:ℝ)
  have he : HasSum (fun n => weight n * (x^(3/2:ℝ))^n) (psi (x^(3/2:ℝ))) :=
    (series_summable ht).hasSum
  unfold H
  convert (he.mul_left (x^(-(1/2:ℝ)))).div_const (Real.sqrt (2*Real.pi)) using 1
  funext n
  rw [leftTerm, A, rpow_index hx]
  ring

theorem has_right {x : ℝ} (hx : 0 < x) : HasSum (rightTerm x) (C x) := by
  have ht := Real.rpow_nonneg hx.le (3/2:ℝ)
  have he : HasSum (fun n => coeff n * (x^(3/2:ℝ))^n) (companion (x^(3/2:ℝ))) :=
    (companion_sum ht).hasSum
  unfold C
  convert (he.mul_left (x^(-(1/2:ℝ)))).div_const (Real.sqrt (2*Real.pi)) using 1
  funext n
  rw [rightTerm, B, rpow_index hx]
  ring

theorem left_pos {x : ℝ} (hx : 0 < x) (n : ℕ) : 0 < leftTerm x n := by
  have h := weight_pos n
  unfold leftTerm A
  positivity

theorem right_bound {x : ℝ} (hx : 0 < x) (n : ℕ) :
    |rightTerm x n| ≤ 2*leftTerm x n := by
  rw [rightTerm, leftTerm, B, A, abs_mul, abs_div, abs_of_pos (Real.rpow_pos_of_pos hx _),
    abs_of_pos (show 0 < Real.sqrt (2*Real.pi) by positivity), ← mul_assoc, ← mul_div_assoc]
  exact mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (coeff_bound n) (by positivity)) (by positivity)

end Susceptibility.Graph.Volterra
