module

public import Susceptibility.Graph.Checked

/-!
The uniform polynomial size bound in §5. Evaluating with the absolute
values of the integer coefficients at three bounds each derivative on
the entire interval.
-/

@[expose] public section
noncomputable section
open Set Polynomial
namespace Susceptibility.Graph
namespace Packed
open Susceptibility.Graph.Packed.Tree

def total (d : ℕ) (s : Tree) := hom (fun c => |c|) d (3 : ℤ) 1 s

theorem hom_bound (d : ℕ) (s : Tree) {x : ℝ} (hx : |x| ≤ 3) :
    |hom id d x 1 s| ≤ (total d s : ℝ) := by
  induction s with
  | term i c => simp [total, hom, abs_mul]
  | node i j k l r ihl ihr =>
    change |hom id d x 1 l * 1^_ + x^_ * hom id d x 1 r| ≤
      ((total d l * 1^((k-d)-(j-d)) + 3^((j-d)-(i-d)) * total d r : ℤ) : ℝ)
    simp only [one_pow, mul_one]
    push_cast
    refine (abs_add_le _ _).trans (add_le_add ihl ?_)
    rw [abs_mul, abs_pow]
    exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hx _) ihr
      (abs_nonneg _) (by positivity)

theorem totals (d : Fin 4) : total d.val rawData ≤ 2^1340 := by
  fin_cases d <;> decide +kernel

set_option exponentiation.threshold 3000 in
theorem derivative_size {d : ℕ} (hd : d < 4) {x : ℝ} (hx : x ∈ Icc (-3 : ℝ) 3) :
    |((derivative^[d]) certifiedPolynomial).eval x| ≤ size := by
  have hh := hom_bound d rawData (abs_le.mpr hx)
  have ht := Int.cast_le (R := ℝ) |>.mpr (totals ⟨d,hd⟩)
  rw [hom_candidate organized (by omega) zero_lt_one,
    div_one, one_pow, mul_one, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2^1320)] at hh
  have H := hh.trans ht
  change _ ≤ (↑((2:ℤ)^1340) : ℝ) at H
  push_cast at H
  unfold certifiedPolynomial size
  linarith

end Packed

/-- Uniform error against the excursion integral, including the first
three derivatives. All polynomial magnitude bounds are proved above. -/
def UniformError : Prop := ∀ d : ℕ, d < 4 → ∀ x ∈ Icc (-3 : ℝ) 3,
  |((deriv : (ℝ → ℝ) → ℝ → ℝ)^[d]) phi x -
    ((derivative^[d]) certifiedPolynomial).eval x| ≤ eta

theorem approximation_from_error (h : UniformError) : Approximation certifiedPolynomial := by
  intro x hx
  have H := fun d hd => And.intro (Packed.derivative_size (d := d) hd hx) (h d hd x hx)
  exact ⟨H 0 (by decide), H 1 (by decide), H 2 (by decide), H 3 (by decide)⟩

end Susceptibility.Graph
