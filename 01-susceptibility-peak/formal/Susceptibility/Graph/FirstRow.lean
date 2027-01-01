module

public import Susceptibility.Graph.WeightNumbers
public import Susceptibility.Graph.Moments

/-!
The initial row as a packed convolution. Reversing the indices in the
weight polynomial puts the moment M_{s+3j} at degree 2700+s in a product.
-/

@[expose] public section
noncomputable section
open Set Polynomial Finset
namespace Susceptibility.Graph.Seeds
open Digits

def initial (s : ℕ) := ∑ j ∈ range 901, w j * m (s+3*j)

def weightPoly : ℕ[X] := ∑ j ∈ range 901, C (w j) * X^(3*(900-j))
def firstPoly := weightPoly * poly m 4237

theorem initial_coeff (s : ℕ) (hs : s ≤ 1536) :
    firstPoly.coeff (2700+s) = initial s := by
  rw [firstPoly, weightPoly, Finset.sum_mul, finsetSum_coeff]
  refine sum_congr rfl fun j hj => ?_
  have h := mem_range.mp hj
  rw [mul_assoc, coeff_C_mul, coeff_X_pow_mul', ite_eq_left (by omega),
    show 2700+s-3*(900-j) = s+3*j by omega, coeff_poly, ite_eq_left (by omega)]

-- Expose each residue as a fixed recursion, so the kernel shares its prefixes.
def mResidue (r i : ℕ) := Nat.rec (motive := fun _ => ℕ) (start r)
    (fun i a => down ((r+6*i+1)*a) (e+2)) i

def mFast (s : ℕ) : ℕ :=
  if s%6 = 0 then mResidue 0 (s/6)
  else if s%6 = 1 then mResidue 1 (s/6)
  else if s%6 = 2 then mResidue 2 (s/6)
  else if s%6 = 3 then mResidue 3 (s/6)
  else if s%6 = 4 then mResidue 4 (s/6)
  else mResidue 5 (s/6)

theorem mFast_eq : mFast = m := by
  funext s
  change mFast s = mResidue (s%6) (s/6)
  unfold mFast
  have h : s%6 < 6 := Nat.mod_lt _ (by decide)
  interval_cases s%6 <;> simp

def base : ℕ := 2^3000
def packedW (b : ℕ) := pack (fun i => w (900-i)) (b^3) 10 0 901
def packedM (b : ℕ) := pack mFast b 13 0 4237
def table (b : ℕ) := packedW b * packedM b

theorem evalW (b : ℕ) : weightPoly.eval b = packedW b := by
  rw [weightPoly, eval_finsetSum, ← Finset.sum_range_reflect, packedW,
      pack_eq _ _ _ _ _ (by decide)]
  refine sum_congr rfl fun i hi => ?_
  have h := mem_range.mp hi
  rw [eval_mul, eval_C, eval_pow, eval_X, show 900-(901-1-i)=i by omega, pow_mul,
    zero_add]

theorem eval_table (b : ℕ) : firstPoly.eval b = table b := by
  rw [firstPoly, eval_mul, evalW, eval_poly _ _ _ 13 (by decide), table, packedM, mFast_eq]

abbrev RowTest (v : ℕ → ℕ) :=
  table 1 < base ∧ pack v 1 11 0 1537 < base ∧
  table base / base^2700 % base^1537 = pack v base 11 0 1537 % base^1537

theorem initial_of_test (v : ℕ → ℕ) (h : RowTest v) {s : ℕ} (hs : s ≤ 1536) :
    initial s = v s := by
  obtain ⟨hl,hr,he⟩ := h
  rw [← eval_table] at hl
  have hn : 1537 ≤ 2^11 := by decide
  rw [← eval_poly v _ _ _ hn] at hr
  rw [← eval_table, ← eval_poly v _ _ _ hn] at he
  have H := congrArg (fun x => x/base^s%base) he
  have hs' : s < 1537 := by omega
  rw [digit_mod hs', digit_mod hs', Nat.div_div_eq_div_mul, ← pow_add,
    digit firstPoly hl, digit _ hr, coeff_poly, ite_eq_left hs', initial_coeff s hs] at H
  exact H

theorem product_error (j s : ℕ) (hj : j < 901) (hs : s ≤ 4236) :
    (scale:ℝ)^2 * (W j * M s) ∈
      Icc (↑(w j * m s:ℕ):ℝ) (↑(w j * m s:ℕ)+2^1641) := by
  obtain ⟨hwa,hwb⟩ := w_accuracy j hj
  obtain ⟨hma,hmb⟩ := m_accuracy s hs
  rw [pow_two, mul_mul_mul_comm, Nat.cast_mul]
  constructor
  · exact mul_le_mul hwa hma (by positivity) ((Nat.cast_nonneg _).trans hwa)
  have he : (w j:ℝ) ≤ 2^1600 := by exact_mod_cast w_le j hj
  have hm := mul_le_of_le_one_right (Nat.cast_nonneg (α := ℝ) scale) (M_le s)
  have hc : (2:ℝ)^292 * scale + (2:ℝ)^1600 * 2^40 ≤ 2^1641 := by
    exact_mod_cast (show 2^292 * scale + 2^1600 * 2^40 ≤ (2:ℕ)^1641 by decide +kernel)
  refine (mul_le_mul_of_nonneg_right hwb
    (mul_nonneg (Nat.cast_nonneg scale) (M_nonneg s))).trans ?_
  rw [add_mul]
  refine (add_le_add (mul_le_mul_of_nonneg_left hmb (Nat.cast_nonneg (w j)))
    (mul_le_mul_of_nonneg_left hm (show (0:ℝ) ≤ 2^292 by positivity))).trans ?_
  rw [mul_add, add_assoc, add_comm ((w j:ℝ)*2^40)]
  apply add_le_add_right
  exact (add_le_add_right
    (mul_le_mul_of_nonneg_right he (show (0:ℝ) ≤ 2^40 by positivity)) _).trans hc

def budgetT : ℕ := 2^1652

theorem initial_error (k : ℕ) (hk : k ≤ 768) :
    (scale:ℝ)^2 * row 0 k ∈
      Icc (initial (2*k):ℝ) ((initial (2*k):ℝ)+budgetT) := by
  rw [row_zero, mul_sum, initial, Nat.cast_sum]
  have h (j : ℕ) (hj : j ∈ range 901) :=
    product_error j (2*k+3*j) (mem_range.mp hj) (by have := mem_range.mp hj; omega)
  constructor
  · exact sum_le_sum fun j hj => (h j hj).1
  · refine (sum_le_sum (s := range 901) fun j hj => (h j hj).2).trans ?_
    rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul]
    exact add_le_add_right (by exact_mod_cast
      (show 901*2^1641 ≤ budgetT by decide +kernel)) _

end Susceptibility.Graph.Seeds
