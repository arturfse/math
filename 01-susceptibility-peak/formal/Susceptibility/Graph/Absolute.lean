module

public import Susceptibility.Graph.Packed

/-!
Majorize integer polynomials coefficient by coefficient. Evaluate the
majorant at one to bound every coefficient before packing.
-/

@[expose] public section
noncomputable section
open Polynomial Finset
namespace Susceptibility.Graph.Packed

def Majorizes (p q : Polynomial ℤ) := ∀ i, |p.coeff i| ≤ q.coeff i

def Bound (p : Polynomial ℤ) (m : ℤ) : Prop :=
  ∃ q, Majorizes p q ∧ q.eval 1 = m

namespace Bound
variable {p q : Polynomial ℤ} {m n : ℤ}

theorem coeff (h : Bound p m) (i : ℕ) : |p.coeff i| ≤ m := by
  obtain ⟨q,hq,rfl⟩ := h
  refine (hq i).trans ?_
  rw [eval_eq_sum_range]
  simp only [one_pow, mul_one]
  have hnonneg : ∀ j, 0 ≤ q.coeff j := fun j => (abs_nonneg _).trans (hq j)
  by_cases hi : i < q.natDegree + 1
  · exact single_le_sum (fun j _ => hnonneg j) (mem_range.mpr hi)
  · rw [coeff_eq_zero_of_natDegree_lt (by omega)]
    exact sum_nonneg fun j _ => hnonneg j

theorem const (a : ℤ) : Bound (C a) |a| := by
  refine ⟨C |a|, fun i => ?_, eval_C⟩
  simp only [coeff_C]
  split <;> simp

theorem int (a : ℤ) : Bound (a : Polynomial ℤ) |a| := by
  simpa using const a

theorem var : Bound X 1 := by
  refine ⟨X, fun i => ?_, eval_X⟩
  simp only [coeff_X]
  split <;> simp

theorem add (h : Bound p m) (g : Bound q n) : Bound (p+q) (m+n) := by
  obtain ⟨a,ha,rfl⟩ := h
  obtain ⟨b,hb,rfl⟩ := g
  refine ⟨a+b, fun i => ?_, eval_add⟩
  rw [coeff_add, coeff_add]
  exact (abs_add_le _ _).trans (add_le_add (ha i) (hb i))

theorem sub (h : Bound p m) (g : Bound q n) : Bound (p-q) (m+n) := by
  obtain ⟨a,ha,rfl⟩ := h
  obtain ⟨b,hb,rfl⟩ := g
  refine ⟨a+b, fun i => ?_, eval_add⟩
  rw [coeff_sub, coeff_add]
  exact (abs_sub _ _).trans (add_le_add (ha i) (hb i))

theorem mul (h : Bound p m) (g : Bound q n) : Bound (p*q) (m*n) := by
  obtain ⟨a,ha,rfl⟩ := h
  obtain ⟨b,hb,rfl⟩ := g
  refine ⟨a*b, fun i => ?_, eval_mul⟩
  rw [coeff_mul, coeff_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
  rw [abs_mul]
  exact mul_le_mul (ha _) (hb _) (abs_nonneg _) ((abs_nonneg _).trans (ha _))

theorem pow (h : Bound p m) (k : ℕ) : Bound (p^k) (m^k) := by
  induction k with
  | zero => simpa using const 1
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact ih.mul h

end Bound
end Susceptibility.Graph.Packed
