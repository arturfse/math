module

public import Susceptibility.Graph.ExcursionCut
public import Mathlib.Analysis.Complex.TaylorSeries
public import Mathlib.Analysis.Complex.Liouville

/-!
The uniform Cauchy bound in §5 is applied to the integrand at each u.
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
namespace Susceptibility.Graph

def exponentC (x : ℝ) (z : ℂ) :=
  -(↑(x^3/6 : ℝ) : ℂ) + ↑(x^2/2 : ℝ) * z - ↑(x/2 : ℝ) * z^2

def entireDensity (u : ℝ) (z : ℂ) :=
  (cutoffSeries u : ℂ) * Complex.exp (exponentC (spatial u) z)

theorem density_entire (u : ℝ) : Differentiable ℂ (entireDensity u) := by
  unfold entireDensity exponentC
  fun_prop

theorem cubic_top {x : ℝ} (hx : 0 ≤ x) : -x^3/16 + 18*x ≤ 118 := by
  have H := mul_nonneg (sq_nonneg (x-49/5)) (show 0 ≤ x+2*(49/5) by positivity)
  linarith

theorem circle_exponent {x : ℝ} (hx : 0 ≤ x) {z : ℂ} (hz : ‖z‖ = 6) :
    x^3/24 + (exponentC x z).re ≤ 118 := by
  have H := Complex.normSq_eq_norm_sq z
  rw [Complex.normSq_apply, hz] at H
  have h := mul_nonneg hx (sq_nonneg (z.re-x/4))
  unfold exponentC
  rw [sq z]
  simp only [Complex.sub_re, Complex.add_re, Complex.neg_re, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  linarith [cubic_top hx, congrArg (fun y => x*y) H]

theorem circle_constant : (4:ℝ)*(1+2^16)*Real.exp 118 ≤ 2^207 := by
  have H := pow_le_pow_left₀ (Real.exp_pos _).le exp_upper 118
  rw [← Real.exp_natCast_mul, Nat.cast_ofNat, mul_one] at H
  linarith

theorem circle_norm {u : ℝ} (hu : u ∈ Ioc (0:ℝ) 1) {z : ℂ} (hz : ‖z‖ = 6) :
    ‖entireDensity u z‖ ≤ 2^207 := by
  have hu' := hu.1
  have hn : 0 ≤ cutoffSeries u := by
    refine Finset.sum_nonneg fun k _ => mul_nonneg (weight_pos k).le (by positivity)
  have he : cutoffSeries u ≤ 4*(1+2^16)*Real.exp (512*u^6/3) := by
    have H := (cutoff_error hu'.le hu.2).1
    have h := pow_le_pow_left₀ hu'.le hu.2 8
    refine (sub_nonneg.mp H).trans ((psi_spatial hu'.le).trans ?_)
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have hc := circle_exponent (show 0 ≤ spatial u by unfold spatial; positivity) hz
  rw [show (spatial u)^3/24 = 512*u^6/3 by unfold spatial; ring] at hc
  rw [entireDensity, norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg hn]
  refine (mul_le_mul_of_nonneg_right he (Real.exp_pos _).le).trans ?_
  rw [mul_assoc, ← Real.exp_add]
  exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hc) (by positivity)).trans
    circle_constant

theorem density_cauchy {u : ℝ} (hu : u ∈ Ioc (0:ℝ) 1) (n : ℕ) :
    ‖iteratedDeriv n (entireDensity u) 0‖ ≤ n.factorial * (2:ℝ)^207 / 6^n := by
  refine Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n (by norm_num)
    (density_entire u).diffContOnCl ?_
  intro z hz
  exact circle_norm hu (by simpa [Metric.mem_sphere] using hz)

theorem density_entire_deriv (u : ℝ) (d : ℕ) :
    Differentiable ℂ (iteratedDeriv d (entireDensity u)) := by
  induction d with
  | zero => simpa using density_entire u
  | succ d ih =>
    rw [iteratedDeriv_succ]
    exact ih.deriv

def seriesTerm (d : ℕ) (u : ℝ) (z : ℂ) (n : ℕ) :=
  ((n.factorial:ℂ)⁻¹ * z^n) * iteratedDeriv (n+d) (entireDensity u) 0

theorem seriesTerm_sum (d : ℕ) (u : ℝ) (z : ℂ) :
    HasSum (seriesTerm d u z) (iteratedDeriv d (entireDensity u) z) := by
  have H := Complex.hasSum_taylorSeries_of_entire (density_entire_deriv u d) 0 z
  unfold seriesTerm
  simpa only [sub_zero, smul_eq_mul, ← mul_assoc, iteratedDeriv_eq_iterate,
    Function.iterate_add_apply] using H

theorem seriesTerm_bound {d : ℕ} (hd : d < 4) {u : ℝ} (hu : u ∈ Ioc (0:ℝ) 1)
    {z : ℂ} (hz : ‖z‖ ≤ 3) {n : ℕ} (hn : 385 ≤ n+d) :
    ‖seriesTerm d u z n‖ ≤ 2^207 * ((n+d : ℕ):ℝ)^3 / 2^(n+d) := by
  rw [seriesTerm, norm_mul, norm_mul, norm_inv, Complex.norm_natCast, norm_pow]
  have h1 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hz n)
    (inv_nonneg.mpr (Nat.cast_nonneg (α := ℝ) n.factorial))
  refine (mul_le_mul h1 (density_cauchy hu (n+d)) (norm_nonneg _) (by positivity)).trans ?_
  have h2 : ((n+d).factorial : ℝ) = n.factorial * ((n+d).descFactorial d : ℝ) := by
    have H := Nat.factorial_mul_descFactorial (show d ≤ n+d by omega)
    rw [Nat.add_sub_cancel] at H
    exact_mod_cast H.symm
  have h3 : (((n+d).descFactorial d) : ℝ) ≤ ((n+d : ℕ):ℝ)^3 := by
    exact_mod_cast (Nat.descFactorial_le_pow (n+d) d).trans
      (Nat.pow_le_pow_right (by omega) (by omega : d ≤ 3))
  rw [h2, show (6 : ℝ)^(n+d) = 2^(n+d)*3^(n+d) by rw [← mul_pow]; norm_num]
  have hf : 0 < (n.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos n
  have h4 := pow_le_pow_right₀ (show (1:ℝ) ≤ 3 by norm_num) (show n ≤ n+d by omega)
  field_simp
  nlinarith [mul_le_mul h3 h4 (by positivity) (by positivity)]

def budgetTerm (n : ℕ) := (2:ℝ)^207 * (n:ℝ)^3/2^n

theorem budgetTerm_step {n : ℕ} (hn : 385 ≤ n) :
    budgetTerm (n+1) ≤ (2/3)*budgetTerm n := by
  have hn' : (385:ℝ) ≤ n := by exact_mod_cast hn
  unfold budgetTerm
  rw [pow_succ (2:ℝ) n, Nat.cast_add, Nat.cast_one]
  field_simp
  have h1 : (n:ℝ)+1 ≤ (386/385)*n := by linarith
  linarith [pow_le_pow_left₀ (by positivity) h1 3, pow_nonneg (Nat.cast_nonneg (α := ℝ) n) 3]

theorem budgetTerm_geom (n : ℕ) :
    budgetTerm (n+385) ≤ budgetTerm 385 * (2/3)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show n+1+385 = n+385+1 by omega, pow_succ]
    exact (budgetTerm_step (by omega)).trans (by linarith)

set_option exponentiation.threshold 500 in
theorem seriesTerm_error {d : ℕ} (hd : d < 4) {u : ℝ} (hu : u ∈ Ioc (0:ℝ) 1)
    {z : ℂ} (hz : ‖z‖ ≤ 3) :
    ‖iteratedDeriv d (entireDensity u) z -
      ∑ n ∈ Finset.range (385-d), seriesTerm d u z n‖ ≤ 1 / 2^150 := by
  have H := (hasSum_nat_add_iff' (385-d)).mpr (seriesTerm_sum d u z)
  have he := (hasSum_geometric_of_lt_one (show (0:ℝ) ≤ 2/3 by norm_num)
    (by norm_num)).mul_left (budgetTerm 385)
  rw [← H.tsum_eq]
  refine (norm_tsum_le_tsum_norm H.summable.norm).trans ?_
  refine (H.summable.norm.tsum_le_tsum (fun n => ?_) he.summable).trans ?_
  · refine (seriesTerm_bound hd hu hz (by omega)).trans ?_
    change budgetTerm (n+(385-d)+d) ≤ _
    rw [show n+(385-d)+d = n+385 by omega]
    exact budgetTerm_geom n
  · rw [he.tsum_eq]
    norm_num [budgetTerm]

end Susceptibility.Graph
