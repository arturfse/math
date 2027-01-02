module

public import Mathlib.RingTheory.Polynomial.Pochhammer
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.Algebra.Polynomial
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# The one-dimensional problem

A nonnegative weight `P` on `{0, …, N}` with `P 0 = 0` whose moments up to degree `t` are
proportional to those of the counting measure.
-/

namespace AC
open Polynomial Finset

/-- The second order difference operator of the Hahn polynomials, acting on functions. -/
def T (c M : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  (x + 1) * (M - x) * (f x - f (x + 1)) + x * (M + c - x) * (f x - f (x - 1))

/-- Falling factorials as functions. -/
noncomputable def ff (k : ℕ) (x : ℝ) : ℝ := (descPochhammer ℝ k).eval x

lemma ff_zero (x : ℝ) : ff 0 x = 1 := by simp [ff]

lemma ff_succ (k : ℕ) (x : ℝ) : ff (k + 1) x = ff k x * (x - k) := by
  simp [ff, descPochhammer_succ_eval]

lemma ff_succ_left (k : ℕ) (x : ℝ) : ff (k + 1) x = x * ff k (x - 1) := by
  induction k generalizing x with
  | zero => simp [ff_succ, ff_zero]
  | succ k ih => rw [ff_succ, ih, ff_succ]; push_cast; ring

/-- `T` acts on falling factorials by a two-term rule. -/
lemma T_ff_succ (c M : ℝ) (k : ℕ) (x : ℝ) :
    T c M (ff (k + 1)) x =
      (k + 1) * (k + 1 + c) * ff (k + 1) x - (k + 1) ^ 2 * (M - k) * ff k x := by
  have h1 : ff (k + 1) (x + 1) = (x + 1) * ff k x := by
    rw [ff_succ_left]; congr 2; ring
  have h2 : ff (k + 1) x = ff k x * (x - k) := ff_succ k x
  have h3 : x * ff (k + 1) (x - 1) = ff k x * (x - k) * (x - (k + 1)) := by
    rw [← ff_succ_left, ff_succ, ff_succ]; push_cast; ring
  unfold T
  have : x * (M + c - x) * (ff (k + 1) x - ff (k + 1) (x - 1))
      = (M + c - x) * (x * ff (k + 1) x - x * ff (k + 1) (x - 1)) := by ring
  rw [this, h3, h1, h2]; ring

lemma T_ff_zero (c M x : ℝ) : T c M (ff 0) x = 0 := by simp [T, ff_zero]

/-- Summation by parts: `T` is symmetric for the weight `w`. -/
lemma T_symm (c M : ℝ) (w : ℝ → ℝ) (hw : ∀ x, w x * (M - x) = w (x + 1) * (M + c - 1 - x))
    (f g : ℝ → ℝ) (n : ℕ) :
    ∑ a ∈ range n, (w a * (T c M f a * g a) - w a * (f a * T c M g a)) =
      n * (w n * (M + c - n)) * (f (n - 1) * g n - f n * g (n - 1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih]
    have h := hw n
    unfold T
    push_cast
    have e : (n : ℝ) + 1 - 1 = n := by ring
    rw [e]
    linear_combination (n + 1) * (f n * g (n + 1) - f (n + 1) * g n) * h

/-- Coefficients of the eigenpolynomial of degree `m` in the falling factorial basis. -/
noncomputable def cf (c M : ℝ) (m : ℕ) : ℕ → ℝ
  | 0 => 1
  | k + 1 => - cf c M m k * (m * (m + c) - k * (k + c)) / ((k + 1) ^ 2 * (M - k))

/-- The Hahn polynomial `1 + …` of degree `m`. -/
noncomputable def hahn (c M : ℝ) (m : ℕ) : ℝ[X] :=
  ∑ k ∈ range (m + 1), C (cf c M m k) * descPochhammer ℝ k

lemma hahn_eval (c M : ℝ) (m : ℕ) (x : ℝ) :
    (hahn c M m).eval x = ∑ k ∈ range (m + 1), cf c M m k * ff k x := by
  simp [hahn, eval_finsetSum, ff]

lemma hahn_natDegree_le (c M : ℝ) (m : ℕ) : (hahn c M m).natDegree ≤ m := by
  refine natDegree_sum_le_of_forall_le _ _ fun k hk => ?_
  refine (natDegree_C_mul_le _ _).trans ?_
  rw [descPochhammer_natDegree]
  exact Nat.lt_succ_iff.mp (mem_range.mp hk)

lemma ff_at_zero (k : ℕ) : ff (k + 1) 0 = 0 := by rw [ff_succ_left]; simp

lemma hahn_eval_zero (c M : ℝ) (m : ℕ) : (hahn c M m).eval 0 = 1 := by
  rw [hahn_eval, sum_range_succ']
  simp [ff_at_zero, ff_zero, cf]

lemma T_add (c M : ℝ) (f g : ℝ → ℝ) (x : ℝ) :
    T c M (fun y => f y + g y) x = T c M f x + T c M g x := by unfold T; ring

lemma T_smul (c M r : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    T c M (fun y => r * f y) x = r * T c M f x := by unfold T; ring

/-- Partial sums of the eigenvalue equation. -/
lemma partial_eigen (c M : ℝ) (m : ℕ) (hM : (m : ℝ) ≤ M) (x : ℝ) :
    ∀ n, n ≤ m →
      T c M (fun y => ∑ k ∈ range (n + 1), cf c M m k * ff k y) x
        = m * (m + c) * ∑ k ∈ range (n + 1), cf c M m k * ff k x
          - cf c M m n * (m * (m + c) - n * (n + c)) * ff n x := by
  intro n
  induction n with
  | zero =>
    intro _
    simp [ff_zero, cf, T]
  | succ n ih =>
    intro hn
    have hnm : (n : ℝ) + 1 ≤ m := by exact_mod_cast hn
    have hne : M - n ≠ 0 := by
      have : (n : ℝ) < M := by linarith
      exact (sub_pos.mpr this).ne'
    have e1 : (fun y => ∑ k ∈ range (n + 1 + 1), cf c M m k * ff k y)
        = fun y => (fun z => ∑ k ∈ range (n + 1), cf c M m k * ff k z) y
            + (fun z => cf c M m (n + 1) * ff (n + 1) z) y := by
      funext y; simp [sum_range_succ]
    rw [e1, T_add, T_smul, T_ff_succ, ih (by omega), sum_range_succ _ (n + 1)]
    have h2 : cf c M m (n + 1) * ((n + 1) ^ 2 * (M - n))
        = - cf c M m n * (m * (m + c) - n * (n + c)) := by
      rw [cf]; field_simp
    push_cast
    linear_combination (-(ff n x)) * h2

/-- The eigenvalue equation. -/
lemma hahn_eigen (c M : ℝ) (m : ℕ) (hM : (m : ℝ) ≤ M) (x : ℝ) :
    T c M (fun y => (hahn c M m).eval y) x = m * (m + c) * (hahn c M m).eval x := by
  have h := partial_eigen c M m hM x m le_rfl
  have e : (fun y => (hahn c M m).eval y)
      = fun y => ∑ k ∈ range (m + 1), cf c M m k * ff k y := by
    funext y; exact hahn_eval c M m y
  rw [e, h, hahn_eval]; ring

/-- A linear functional that kills the falling factorials up to degree `d` kills every polynomial
of degree at most `d`. -/
lemma span_ff (L : (ℝ → ℝ) → ℝ) (hadd : ∀ f g, L (fun y => f y + g y) = L f + L g)
    (hsmul : ∀ (r : ℝ) f, L (fun y => r * f y) = r * L f) (d : ℕ) (h : ∀ k ≤ d, L (ff k) = 0) :
    ∀ g : ℝ[X], g.natDegree ≤ d → L (fun y => g.eval y) = 0 := by
  induction d with
  | zero =>
    intro g hg
    have : g = C (g.coeff 0) := eq_C_of_natDegree_le_zero hg
    have e : (fun y => g.eval y) = fun y => g.coeff 0 * ff 0 y := by
      funext y; rw [this]; simp [ff_zero]
    rw [e, hsmul, h 0 le_rfl, mul_zero]
  | succ d ih =>
    intro g hg
    set r := g - C (g.coeff (d + 1)) * descPochhammer ℝ (d + 1) with hr
    have hm := monic_descPochhammer ℝ (d + 1)
    have hdeg : (descPochhammer ℝ (d + 1)).natDegree = d + 1 := descPochhammer_natDegree ℝ (d + 1)
    have hrd : r.natDegree ≤ d := by
      refine natDegree_le_iff_coeff_eq_zero.mpr fun k hk => ?_
      rcases Nat.lt_or_ge (d + 1) k with h1 | h1
      · rw [hr, coeff_sub, coeff_C_mul, coeff_eq_zero_of_natDegree_lt (by omega),
          coeff_eq_zero_of_natDegree_lt (p := descPochhammer ℝ (d + 1)) (by omega)]
        simp
      · have : k = d + 1 := by omega
        subst this
        have : (descPochhammer ℝ (d + 1)).coeff (d + 1) = 1 := by
          have := hm.coeff_natDegree; rwa [hdeg] at this
        rw [hr, coeff_sub, coeff_C_mul, this]; ring
    have e : (fun y => g.eval y)
        = fun y => (fun z => r.eval z) y + (fun z => g.coeff (d + 1) * ff (d + 1) z) y := by
      funext y; simp [hr, ff]
    rw [e, hadd, hsmul, h (d + 1) le_rfl, ih (fun k hk => h k (by omega)) r hrd]
    simp

/-- Orthogonality of the eigenpolynomial to all polynomials of smaller degree. -/
lemma hahn_orth (c : ℝ) (hc : 0 < c) (M : ℕ) (m : ℕ) (hM : m ≤ M) (w : ℝ → ℝ)
    (hw : ∀ x, w x * (M - x) = w (x + 1) * (M + c - 1 - x))
    (hend : w (M + 1) * (c - 1) = 0) (g : ℝ[X]) (hg : g.natDegree < m) :
    ∑ a ∈ range (M + 1), w a * (hahn c M m).eval (a : ℝ) * g.eval (a : ℝ) = 0 := by
  obtain ⟨d, rfl⟩ : ∃ d, m = d + 1 := ⟨m - 1, by omega⟩
  set p : ℝ → ℝ := fun y => (hahn c M (d + 1)).eval y with hp
  have hMr : ((d + 1 : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have sym : ∀ f : ℝ → ℝ, ∑ a ∈ range (M + 1), w a * (T c M p a * f a)
      = ∑ a ∈ range (M + 1), w a * (p a * T c M f a) := by
    intro f
    have h := T_symm c M w hw p f (M + 1)
    rw [sum_sub_distrib] at h
    have h0 : w ((M + 1 : ℕ) : ℝ) * (M + c - ((M + 1 : ℕ) : ℝ)) = 0 := by
      push_cast; linear_combination hend
    rw [h0] at h
    linarith
  have key : ∀ k ≤ d, ∑ a ∈ range (M + 1), w a * (p a * ff k a) = 0 := by
    intro k
    induction k with
    | zero =>
      intro _
      have h := sym (ff 0)
      simp_rw [T_ff_zero, hp, hahn_eigen c M (d + 1) hMr] at h
      have h' : ((d + 1 : ℕ) : ℝ) * (((d + 1 : ℕ) : ℝ) + c)
          * ∑ a ∈ range (M + 1), w a * (p a * ff 0 a) = 0 := by
        rw [mul_sum]; simp only [mul_zero, sum_const_zero] at h
        rw [← h]; refine sum_congr rfl fun a _ => ?_
        simp only [hp]; ring
      refine (mul_eq_zero.mp h').resolve_left ?_
      positivity
    | succ k ih =>
      intro hk
      have h := sym (ff (k + 1))
      simp_rw [T_ff_succ, hp, hahn_eigen c M (d + 1) hMr] at h
      have h0 := ih (by omega)
      have h' : (((d + 1 : ℕ) : ℝ) * (((d + 1 : ℕ) : ℝ) + c) - (k + 1) * (k + 1 + c))
          * ∑ a ∈ range (M + 1), w a * (p a * ff (k + 1) a) = 0 := by
        have e1 : ∑ a ∈ range (M + 1), w a * (((d + 1 : ℕ) : ℝ) * (((d + 1 : ℕ) : ℝ) + c)
            * (hahn c M (d + 1)).eval (a : ℝ) * ff (k + 1) a)
            = ((d + 1 : ℕ) : ℝ) * (((d + 1 : ℕ) : ℝ) + c)
              * ∑ a ∈ range (M + 1), w a * (p a * ff (k + 1) a) := by
          rw [mul_sum]; refine sum_congr rfl fun a _ => ?_
          simp only [hp]; ring
        have e2 : ∑ a ∈ range (M + 1), w a * ((hahn c M (d + 1)).eval (a : ℝ)
            * ((k + 1) * (k + 1 + c) * ff (k + 1) a - (k + 1) ^ 2 * (M - k) * ff k a))
            = (k + 1) * (k + 1 + c) * ∑ a ∈ range (M + 1), w a * (p a * ff (k + 1) a)
              - (k + 1) ^ 2 * (M - k) * ∑ a ∈ range (M + 1), w a * (p a * ff k a) := by
          rw [mul_sum, mul_sum, ← sum_sub_distrib]; refine sum_congr rfl fun a _ => ?_
          simp only [hp]; ring
        rw [e1, e2, h0] at h
        linear_combination h
      refine (mul_eq_zero.mp h').resolve_left ?_
      have h1 : (k : ℝ) + 1 < ((d + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : k + 1 < d + 1)
      have h2 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      have : 0 < ((d + 1 : ℕ) : ℝ) * (((d + 1 : ℕ) : ℝ) + c) - (k + 1) * (k + 1 + c) := by
        nlinarith
      exact this.ne'
  have := span_ff (fun f => ∑ a ∈ range (M + 1), w a * (p a * f a))
    (fun f g => by simp only [mul_add, sum_add_distrib])
    (fun r f => by rw [mul_sum]; exact sum_congr rfl fun a _ => by ring) d key g (by omega)
  simpa only [hp, mul_assoc] using this

end AC
