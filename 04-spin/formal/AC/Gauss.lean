module

public import AC.OneDim

@[expose] public section

/-!
# The quadrature argument

`Design N t P κ`: a nonnegative weight on `{0, …, N}`, vanishing at `0`, which integrates all
polynomials of degree at most `t` like `κ` times the counting measure.
-/

namespace AC
open Polynomial Finset

structure Design (N t : ℕ) (P : ℕ → ℝ) (κ : ℝ) : Prop where
  nonneg : ∀ a, 0 ≤ P a
  zero : P 0 = 0
  pos : 0 < κ
  mom : ∀ g : ℝ[X], g.natDegree ≤ t →
    ∑ a ∈ range (N + 1), P a * g.eval (a : ℝ) = κ * ∑ a ∈ range (N + 1), g.eval (a : ℝ)

variable {N t M m : ℕ} {P : ℕ → ℝ} {κ : ℝ}

lemma Design.mono {s : ℕ} (h : Design N t P κ) (hs : s ≤ t) : Design N s P κ :=
  ⟨h.nonneg, h.zero, h.pos, fun g hg => h.mom g (hg.trans hs)⟩

/-- A polynomial of small degree that vanishes on the support of `P` is zero. -/
lemma Design.kill (h : Design N t P κ) (W r : ℝ[X]) (hW : ∀ a ≤ N, 0 ≤ W.eval (a : ℝ))
    (hW' : ∀ a ≤ M, 0 < W.eval (a : ℝ)) (hMN : M ≤ N) (hr : r.natDegree < M + 1)
    (hdeg : W.natDegree + 2 * r.natDegree ≤ t)
    (hz : ∀ a ≤ N, P a * (W.eval (a : ℝ) * r.eval (a : ℝ) ^ 2) = 0) : r = 0 := by
  have hd : (W * r ^ 2).natDegree ≤ t := by
    refine natDegree_mul_le.trans ?_
    have := natDegree_pow_le (p := r) (n := 2)
    omega
  have hm := h.mom _ hd
  have h0 : ∑ a ∈ range (N + 1), P a * (W * r ^ 2).eval (a : ℝ) = 0 := by
    refine sum_eq_zero fun a ha => ?_
    rw [eval_mul, eval_pow]; exact hz a (Nat.lt_succ_iff.mp (mem_range.mp ha))
  rw [h0] at hm
  have h1 : ∑ a ∈ range (N + 1), (W * r ^ 2).eval (a : ℝ) = 0 :=
    (mul_eq_zero.mp hm.symm).resolve_left h.pos.ne'
  have h2 := (sum_eq_zero_iff_of_nonneg (fun a ha => by
    rw [eval_mul, eval_pow]
    exact mul_nonneg (hW a (Nat.lt_succ_iff.mp (mem_range.mp ha))) (sq_nonneg _))).mp h1
  refine eq_zero_of_natDegree_lt_card_of_eval_eq_zero r (ι := Fin (M + 1))
    (f := fun i => ((i : ℕ) : ℝ)) (fun i j hij => Fin.ext (by simpa using hij)) (fun i => ?_)
    (by simpa using hr)
  have hi : (i : ℕ) ≤ M := Nat.lt_succ_iff.mp i.2
  have h3 := h2 i (mem_range.mpr (by omega))
  rw [eval_mul, eval_pow] at h3
  exact pow_eq_zero_iff (two_ne_zero) |>.mp ((mul_eq_zero.mp h3).resolve_left (hW' i hi).ne')

/-- The orthogonal polynomial has no root below `1`. -/
lemma Design.no_low_root (h : Design N t P κ) (W p : ℝ[X]) (hW : ∀ a ≤ N, 0 ≤ W.eval (a : ℝ))
    (hW' : ∀ a ≤ M, 0 < W.eval (a : ℝ)) (hMN : M ≤ N) (hp : p.natDegree ≤ m) (hm : 1 ≤ m)
    (hmM : m ≤ M + 1) (hdeg : W.natDegree + 2 * m - 1 ≤ t)
    (horth : ∀ g : ℝ[X], g.natDegree < m →
      ∑ a ∈ range (N + 1), W.eval (a : ℝ) * p.eval (a : ℝ) * g.eval (a : ℝ) = 0)
    {x : ℝ} (hx : x < 1) (hroot : p.eval x = 0) : p = 0 := by
  set q := p /ₘ (X - C x) with hq
  have hpq : (X - C x) * q = p := mul_divByMonic_eq_iff_isRoot.mpr hroot
  have hqd : q.natDegree ≤ m - 1 := by
    rw [hq, natDegree_divByMonic _ (monic_X_sub_C x), natDegree_X_sub_C]; omega
  have hd : (W * p * q).natDegree ≤ t := by
    refine natDegree_mul_le.trans ?_
    have := natDegree_mul_le (p := W) (q := p)
    omega
  have hmom := h.mom _ hd
  have e0 : ∑ a ∈ range (N + 1), (W * p * q).eval (a : ℝ) = 0 := by
    rw [← horth q (by omega)]; exact sum_congr rfl fun a _ => by simp
  rw [e0, mul_zero] at hmom
  have hnn : ∀ a ∈ range (N + 1), 0 ≤ P a * (W * p * q).eval (a : ℝ) := by
    intro a ha
    have haN : a ≤ N := Nat.lt_succ_iff.mp (mem_range.mp ha)
    rcases Nat.eq_zero_or_pos a with rfl | h1
    · simp [h.zero]
    · have h1' : (1 : ℝ) ≤ a := by exact_mod_cast h1
      have : (W * p * q).eval (a : ℝ) = W.eval (a : ℝ) * ((a - x) * q.eval (a : ℝ) ^ 2) := by
        rw [← hpq]; simp; ring
      rw [this]
      exact mul_nonneg (h.nonneg a) (mul_nonneg (hW a haN)
        (mul_nonneg (by linarith) (sq_nonneg _)))
  have hz := (sum_eq_zero_iff_of_nonneg hnn).mp hmom
  have hq0 : q = 0 := by
    refine h.kill W q hW hW' hMN (by omega) (by omega) fun a haN => ?_
    rcases Nat.eq_zero_or_pos a with rfl | h1
    · simp [h.zero]
    · have h1' : (1 : ℝ) ≤ a := by exact_mod_cast h1
      have h2 := hz a (mem_range.mpr (by omega))
      have : P a * (W * p * q).eval (a : ℝ)
          = (a - x) * (P a * (W.eval (a : ℝ) * q.eval (a : ℝ) ^ 2)) := by
        rw [← hpq]; simp; ring
      rw [this] at h2
      exact (mul_eq_zero.mp h2).resolve_left (by linarith : (0 : ℝ) < a - x).ne'
  rw [← hpq, hq0, mul_zero]

/-- If `1` is a root of the orthogonal polynomial, then all its roots are natural numbers. -/
lemma Design.no_frac_root (h : Design N t P κ) (W p : ℝ[X]) (hW : ∀ a ≤ N, 0 ≤ W.eval (a : ℝ))
    (hW' : ∀ a ≤ M, 0 < W.eval (a : ℝ)) (hMN : M ≤ N) (hp : p.natDegree ≤ m) (hm : 2 ≤ m)
    (hmM : m ≤ M + 1) (hdeg : W.natDegree + 2 * m - 1 ≤ t)
    (horth : ∀ g : ℝ[X], g.natDegree < m →
      ∑ a ∈ range (N + 1), W.eval (a : ℝ) * p.eval (a : ℝ) * g.eval (a : ℝ) = 0)
    (h1 : p.eval 1 = 0) {x : ℝ} (hx : ∀ a : ℕ, x ≠ a) (hroot : p.eval x = 0) : p = 0 := by
  set q := p /ₘ (X - C 1) with hq
  have hpq : (X - C 1) * q = p := mul_divByMonic_eq_iff_isRoot.mpr h1
  have hqd : q.natDegree ≤ m - 1 := by
    rw [hq, natDegree_divByMonic _ (monic_X_sub_C 1), natDegree_X_sub_C]; omega
  have hqx : q.eval x = 0 := by
    have : (x - 1) * q.eval x = 0 := by rw [← hroot, ← hpq]; simp
    exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr (by simpa using hx 1))
  set r := q /ₘ (X - C x) with hr
  have hqr : (X - C x) * r = q := mul_divByMonic_eq_iff_isRoot.mpr hqx
  have hrd : r.natDegree ≤ m - 2 := by
    rw [hr, natDegree_divByMonic _ (monic_X_sub_C x), natDegree_X_sub_C]; omega
  have hd : (W * p * q).natDegree ≤ t := by
    refine natDegree_mul_le.trans ?_
    have := natDegree_mul_le (p := W) (q := p)
    omega
  have hmom := h.mom _ hd
  have e0 : ∑ a ∈ range (N + 1), (W * p * q).eval (a : ℝ) = 0 := by
    rw [← horth q (by omega)]; exact sum_congr rfl fun a _ => by simp
  rw [e0, mul_zero] at hmom
  have hnn : ∀ a ∈ range (N + 1), 0 ≤ P a * (W * p * q).eval (a : ℝ) := by
    intro a ha
    have haN : a ≤ N := Nat.lt_succ_iff.mp (mem_range.mp ha)
    rcases Nat.eq_zero_or_pos a with rfl | h1
    · simp [h.zero]
    · have h1' : (1 : ℝ) ≤ a := by exact_mod_cast h1
      have : (W * p * q).eval (a : ℝ) = W.eval (a : ℝ) * ((a - 1) * q.eval (a : ℝ) ^ 2) := by
        rw [← hpq]; simp; ring
      rw [this]
      exact mul_nonneg (h.nonneg a) (mul_nonneg (hW a haN)
        (mul_nonneg (by linarith) (sq_nonneg _)))
  have hz := (sum_eq_zero_iff_of_nonneg hnn).mp hmom
  have hsd : ((X - C 1) * r).natDegree ≤ m - 1 := by
    refine natDegree_mul_le.trans ?_
    rw [natDegree_X_sub_C]; omega
  have hs0 : (X - C 1) * r = 0 := by
    refine h.kill W _ hW hW' hMN (by omega) (by omega) fun a haN => ?_
    rcases Nat.lt_trichotomy a 1 with h0 | rfl | h2
    · obtain rfl : a = 0 := by omega
      simp [h.zero]
    · simp
    · have h2' : (1 : ℝ) < a := by exact_mod_cast h2
      have h3 := hz a (mem_range.mpr (by omega))
      have : P a * (W * p * q).eval (a : ℝ)
          = ((a - 1) * (a - x) ^ 2) * (P a * (W.eval (a : ℝ) * r.eval (a : ℝ) ^ 2)) := by
        rw [← hpq, ← hqr]; simp; ring
      rw [this] at h3
      have hne : ((a : ℝ) - 1) * (a - x) ^ 2 ≠ 0 :=
        mul_ne_zero (by linarith : (0 : ℝ) < a - 1).ne' (pow_ne_zero _ (sub_ne_zero.mpr (hx a).symm))
      have h4 := (mul_eq_zero.mp h3).resolve_left hne
      have : P a * (W.eval (a : ℝ) * ((X - C 1) * r).eval (a : ℝ) ^ 2)
          = (a - 1) ^ 2 * (P a * (W.eval (a : ℝ) * r.eval (a : ℝ) ^ 2)) := by simp; ring
      rw [this, h4, mul_zero]
  have hr0 : r = 0 := (mul_eq_zero.mp hs0).resolve_left (X_sub_C_ne_zero 1)
  rw [← hpq, ← hqr, hr0, mul_zero, mul_zero]

end AC
