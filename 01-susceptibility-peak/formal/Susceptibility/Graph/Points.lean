module

public import Susceptibility.Graph.Intervals

/-!
Scalar evaluations with integer numerators and positive denominators.
-/

@[expose] public section
noncomputable section
open Polynomial
namespace Susceptibility.Graph.Packed
open Susceptibility.Graph.Packed.Tree

def valueTest (s : Tree) (d : ℕ) (u v c m : ℤ) :=
  decide (m * 2^1320 * v^(384-d) < c * hom id d u v s)

def rootTest (s : Tree) (u v sign : ℤ) :=
  decide (2^2640 * v^766 < sign * 2^110 * cross s 0 u v)

set_option exponentiation.threshold 3000 in
theorem value_checked {s : Tree} {d : ℕ} {u v c m : ℤ}
    (hs : s.good 0 385 = true) (hd : d ≤ 384) (hv : (0 : ℝ) < v)
    (h : valueTest s d u v c m = true) :
    (m : ℝ) < c * ((derivative^[d]) s.candidate).eval ((u : ℝ)/(v : ℝ)) := by
  have H := Int.cast_lt (R := ℝ) |>.mpr (of_decide_eq_true h)
  push_cast at H
  have he := hom_map (Int.castRingHom ℝ) d u v s
  simp only [Int.coe_castRingHom] at he
  rw [he, hom_candidate hs hd hv] at H
  apply lt_of_mul_lt_mul_left _ (show (0 : ℝ) ≤ 2^1320*(v:ℝ)^(384-d) by positivity)
  linarith

set_option exponentiation.threshold 3000 in
theorem root_checked {s : Tree} {u v sign : ℤ}
    (hs : s.good 0 385 = true) (hv : (0 : ℝ) < v)
    (h : rootTest s u v sign = true) :
    budget < sign * (polyNumerator s.candidate).eval ((u : ℝ)/(v : ℝ)) := by
  have H := Int.cast_lt (R := ℝ) |>.mpr (of_decide_eq_true h)
  have he : ((cross s 0 u v : ℤ) : ℝ) = cross s 0 (u : ℝ) (v : ℝ) := by
    change Int.castRingHom ℝ (cross s 0 u v) = _
    simp only [cross, map_mul, map_sub, hom_map]
    rfl
  push_cast at H
  rw [he, cross_eq hs (by norm_num) hv, num_zero, Nat.sub_zero] at H
  unfold budget
  rw [div_lt_iff₀ (by positivity)]
  apply lt_of_mul_lt_mul_left _ (show (0 : ℝ) ≤ 2^2640*(v:ℝ)^766 by positivity)
  linarith

end Susceptibility.Graph.Packed
