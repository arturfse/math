module

public import AC.Bound1D
public import Mathlib.Data.ZMod.Basic

@[expose] public section

/-!
# The equality case of the one-dimensional problem

If `N = ⌊(t+2)²/4⌋` then `t ∈ {1, 2, 3, 5}`: otherwise the eigenpolynomial has a root strictly
between two consecutive integers.
-/

namespace AC
open Polynomial Finset

variable {t M m : ℕ} {P : ℕ → ℝ} {κ : ℝ}

/-- One step of the recurrence, solved for the next value. -/
lemma step_val {K c y v0 v1 v2 : ℝ} (h1 : y + 1 ≠ 0) (h2 : K - y ≠ 0)
    (h : (y + 1) * (K - y) * (v1 - v2) + y * (K + c - y) * (v1 - v0) = K * v1) :
    v2 = v1 - (K * v1 - y * (K + c - y) * (v1 - v0)) / ((y + 1) * (K - y)) := by
  field_simp
  linear_combination -h

lemma num7_odd (n : ℕ) : (17 : ℝ) * n ^ 3 - 1474 * n ^ 2 + 11160 * n - 21600 ≠ 0 := by
  intro h
  have h' : 17 * n ^ 3 + 11160 * n = 1474 * n ^ 2 + 21600 := by
    have : (17 : ℝ) * n ^ 3 + 11160 * n = 1474 * n ^ 2 + 21600 := by linarith
    exact_mod_cast this
  have h2 := congrArg (Nat.cast : ℕ → ZMod 13) h'
  push_cast at h2
  generalize (n : ZMod 13) = z at h2
  revert z
  decide

lemma num7_even (n : ℕ) :
    (34 : ℝ) * n ^ 4 - 3033 * n ^ 3 + 31493 * n ^ 2 - 105480 * n + 100800 ≠ 0 := by
  intro h
  have h' : 34 * n ^ 4 + 31493 * n ^ 2 + 100800 = 3033 * n ^ 3 + 105480 * n := by
    have : (34 : ℝ) * n ^ 4 + 31493 * n ^ 2 + 100800 = 3033 * n ^ 3 + 105480 * n := by linarith
    exact_mod_cast this
  have h2 := congrArg (Nat.cast : ℕ → ZMod 17) h'
  push_cast at h2
  generalize (n : ZMod 17) = z at h2
  revert z
  decide

/-- Odd order, `m ≥ 4`. -/
lemma frac_root_odd (hm : m * (m + 1) = M) (hM : 20 ≤ M) :
    ∃ x : ℝ, (∀ a : ℕ, x ≠ a) ∧ (hahn 1 M m).eval x = 0 := by
  have hmM : m ≤ M := by nlinarith
  have hlam : (m : ℝ) * (m + 1) = M := by exact_mod_cast hm
  have hrec := fun y => hahn_rec (M := M) (m := m) 1 hmM y
  rw [hlam] at hrec
  have h1 := hahn_at_one (M := M) (m := m) 1 hmM
  rw [hlam] at h1
  set p := hahn 1 M m
  set K : ℝ := (M : ℝ) with hK
  have hK20 : (20 : ℝ) ≤ K := by rw [hK]; exact_mod_cast hM
  have v1 : p.eval 1 = 0 := by
    have : K * p.eval 1 = 0 := by linarith
    exact (mul_eq_zero.mp this).resolve_left (by linarith)
  have v0 : p.eval 0 = 1 := hahn_eval_zero 1 M m
  have n1 : K - 1 ≠ 0 := by linarith
  have n2 : K - 2 ≠ 0 := by linarith
  have n3 : K - 3 ≠ 0 := by linarith
  have n4 : K - 4 ≠ 0 := by linarith
  have n5 : K - 5 ≠ 0 := by linarith
  have n6 : K - 6 ≠ 0 := by linarith
  have n7 : K - 7 ≠ 0 := by linarith
  have v2 : p.eval 2 = -K / (2 * (K - 1)) := by
    have h := hrec 1
    norm_num at h
    rw [v1, v0] at h
    rw [step_val (v2 := p.eval 2) (y := 1) (c := 1) (v0 := 1) (v1 := 0) (by norm_num) n1 (by linarith)]
    field_simp; ring
  have v3 : p.eval 3 = -2 * K / (3 * (K - 1)) := by
    have h := hrec 2
    norm_num at h
    rw [step_val (v2 := p.eval 3) (y := 2) (c := 1) (v0 := p.eval 1) (v1 := p.eval 2) (by norm_num) n2
      (by linarith), v2, v1]
    field_simp; ring
  have v4 : p.eval 4 = -K * (5 * K - 18) / (8 * (K - 3) * (K - 1)) := by
    have h := hrec 3
    norm_num at h
    rw [step_val (v2 := p.eval 4) (y := 3) (c := 1) (v0 := p.eval 2) (v1 := p.eval 3) (by norm_num) n3
      (by linarith), v3, v2]
    field_simp; ring
  have v5 : p.eval 5 = -K * (K - 6) * (7 * K - 24) / (15 * (K - 4) * (K - 3) * (K - 1)) := by
    have h := hrec 4
    norm_num at h
    rw [step_val (v2 := p.eval 5) (y := 4) (c := 1) (v0 := p.eval 3) (v1 := p.eval 4) (by norm_num) n4
      (by linarith), v4, v3]
    field_simp; ring
  have v6 : p.eval 6 = -K * (K - 12) * (37 * K ^ 2 - 302 * K + 600)
      / (144 * (K - 5) * (K - 4) * (K - 3) * (K - 1)) := by
    have h := hrec 5
    norm_num at h
    rw [step_val (v2 := p.eval 6) (y := 5) (c := 1) (v0 := p.eval 4) (v1 := p.eval 5) (by norm_num) n5
      (by linarith), v5, v4]
    field_simp; ring
  have v7 : p.eval 7 = -K * (17 * K ^ 3 - 1474 * K ^ 2 + 11160 * K - 21600)
      / (420 * (K - 5) * (K - 4) * (K - 3) * (K - 1)) := by
    have h := hrec 6
    norm_num at h
    rw [step_val (v2 := p.eval 7) (y := 6) (c := 1) (v0 := p.eval 5) (v1 := p.eval 6) (by norm_num) n6
      (by linarith), v6, v5]
    field_simp; ring
  have v8 : p.eval 8 = K * (887 * K ^ 4 + 4352 * K ^ 3 - 210972 * K ^ 2 + 1254240 * K - 2116800)
      / (5760 * (K - 7) * (K - 5) * (K - 4) * (K - 3) * (K - 1)) := by
    have h := hrec 7
    norm_num at h
    rw [step_val (v2 := p.eval 8) (y := 7) (c := 1) (v0 := p.eval 6) (v1 := p.eval 7) (by norm_num) n7
      (by linarith), v7, v6]
    field_simp; ring
  obtain ⟨u, hu, hKu⟩ : ∃ u : ℝ, 0 ≤ u ∧ K = 20 + u := ⟨K - 20, by linarith, by ring⟩
  have s6 : p.eval 6 < 0 := by
    rw [v6, hKu]
    apply div_neg_of_neg_of_pos
    · have : -(20 + u) * (20 + u - 12) * (37 * (20 + u) ^ 2 - 302 * (20 + u) + 600)
          = -(37 * u ^ 4 + 2214 * u ^ 3 + 48264 * u ^ 2 + 450560 * u + 1497600) := by ring
      rw [this]; have : 0 < 37 * u ^ 4 + 2214 * u ^ 3 + 48264 * u ^ 2 + 450560 * u + 1497600 := by
        positivity
      linarith
    · have a1 : 0 < 20 + u - 5 := by linarith
      have a2 : 0 < 20 + u - 4 := by linarith
      have a3 : 0 < 20 + u - 3 := by linarith
      have a4 : 0 < 20 + u - 1 := by linarith
      positivity
  have s8 : 0 < p.eval 8 := by
    rw [v8, hKu]
    apply div_pos
    · have : (20 + u) * (887 * (20 + u) ^ 4 + 4352 * (20 + u) ^ 3 - 210972 * (20 + u) ^ 2
          + 1254240 * (20 + u) - 2116800) = 887 * u ^ 5 + 93052 * u ^ 4 + 3685188 * u ^ 3
          + 70000720 * u ^ 2 + 643750400 * u + 2306304000 := by ring
      rw [this]; positivity
    · have a0 : 0 < 20 + u - 7 := by linarith
      have a1 : 0 < 20 + u - 5 := by linarith
      have a2 : 0 < 20 + u - 4 := by linarith
      have a3 : 0 < 20 + u - 3 := by linarith
      have a4 : 0 < 20 + u - 1 := by linarith
      positivity
  have s7 : p.eval 7 ≠ 0 := by
    rw [v7]
    refine div_ne_zero (mul_ne_zero (by linarith) (num7_odd M)) ?_
    simp only [ne_eq, mul_eq_zero, not_or]
    exact ⟨⟨⟨⟨by norm_num, n5⟩, n4⟩, n3⟩, n1⟩
  rcases lt_or_gt_of_ne s7 with h | h
  · exact frac_root_of_sign (y := 7) (by norm_num; exact mul_neg_of_neg_of_pos h s8)
  · exact frac_root_of_sign (y := 6) (by norm_num; exact mul_neg_of_neg_of_pos s6 h)

/-- Even order, `m ≥ 2`. -/
lemma frac_root_even (hm : m * (m + 2) = M) (hm2 : 2 ≤ m) :
    ∃ x : ℝ, (∀ a : ℕ, x ≠ a) ∧ (hahn 2 M m).eval x = 0 := by
  have hmM : m ≤ M := by nlinarith
  have hM8 : 8 ≤ M := by nlinarith
  have hlam : (m : ℝ) * (m + 2) = M := by exact_mod_cast hm
  have hrec := fun y => hahn_rec (M := M) (m := m) 2 hmM y
  rw [hlam] at hrec
  have h1 := hahn_at_one (M := M) (m := m) 2 hmM
  rw [hlam] at h1
  set p := hahn 2 M m
  set K : ℝ := (M : ℝ) with hK
  have hK8 : (8 : ℝ) ≤ K := by rw [hK]; exact_mod_cast hM8
  have v1 : p.eval 1 = 0 := by
    have : K * p.eval 1 = 0 := by linarith
    exact (mul_eq_zero.mp this).resolve_left (by linarith)
  have v0 : p.eval 0 = 1 := hahn_eval_zero 2 M m
  have n1 : K - 1 ≠ 0 := by linarith
  have n2 : K - 2 ≠ 0 := by linarith
  have n3 : K - 3 ≠ 0 := by linarith
  have n4 : K - 4 ≠ 0 := by linarith
  have n5 : K - 5 ≠ 0 := by linarith
  have n6 : K - 6 ≠ 0 := by linarith
  have n7 : K - 7 ≠ 0 := by linarith
  have v2 : p.eval 2 = -(K + 1) / (2 * (K - 1)) := by
    have h := hrec 1
    norm_num at h
    rw [v1, v0] at h
    rw [step_val (v2 := p.eval 2) (y := 1) (c := 2) (v0 := 1) (v1 := 0) (by norm_num) n1 (by linarith)]
    field_simp; ring
  have v3 : p.eval 3 = -(K + 1) * (2 * K - 3) / (3 * (K - 2) * (K - 1)) := by
    have h := hrec 2
    norm_num at h
    rw [step_val (v2 := p.eval 3) (y := 2) (c := 2) (v0 := p.eval 1) (v1 := p.eval 2) (by norm_num) n2
      (by linarith), v2, v1]
    field_simp; ring
  have v4 : p.eval 4 = -(K + 1) * (5 * K - 8) / (8 * (K - 2) * (K - 1)) := by
    have h := hrec 3
    norm_num at h
    rw [step_val (v2 := p.eval 4) (y := 3) (c := 2) (v0 := p.eval 2) (v1 := p.eval 3) (by norm_num) n3
      (by linarith), v3, v2]
    field_simp; ring
  have v5 : p.eval 5 = -(K + 1) * (14 * K ^ 2 - 97 * K + 120)
      / (30 * (K - 4) * (K - 2) * (K - 1)) := by
    have h := hrec 4
    norm_num at h
    rw [step_val (v2 := p.eval 5) (y := 4) (c := 2) (v0 := p.eval 3) (v1 := p.eval 4) (by norm_num) n4
      (by linarith), v4, v3]
    field_simp; ring
  have v6 : p.eval 6 = -(K + 1) * (37 * K ^ 3 - 635 * K ^ 2 + 2712 * K - 2880)
      / (144 * (K - 5) * (K - 4) * (K - 2) * (K - 1)) := by
    have h := hrec 5
    norm_num at h
    rw [step_val (v2 := p.eval 6) (y := 5) (c := 2) (v0 := p.eval 4) (v1 := p.eval 5) (by norm_num) n5
      (by linarith), v5, v4]
    field_simp; ring
  rcases Nat.lt_or_ge m 3 with hm3 | hm3
  · -- `m = 2`, `M = 8`
    obtain rfl : m = 2 := by omega
    have hK' : K = 8 := by rw [hK, ← hm]; norm_num
    refine frac_root_of_sign (y := 5) ?_
    norm_num
    rw [v5, v6, hK']; norm_num
  · have hM15 : 15 ≤ M := by nlinarith
    have hK15 : (15 : ℝ) ≤ K := by rw [hK]; exact_mod_cast hM15
    have v7 : p.eval 7 = -(K + 1) * (34 * K ^ 4 - 3033 * K ^ 3 + 31493 * K ^ 2 - 105480 * K
        + 100800) / (840 * (K - 6) * (K - 5) * (K - 4) * (K - 2) * (K - 1)) := by
      have h := hrec 6
      norm_num at h
      rw [step_val (v2 := p.eval 7) (y := 6) (c := 2) (v0 := p.eval 5) (v1 := p.eval 6) (by norm_num) n6
        (by linarith), v6, v5]
      field_simp; ring
    have v8 : p.eval 8 = (K + 1) * (887 * K ^ 5 + 2578 * K ^ 4 - 236245 * K ^ 3 + 1910544 * K ^ 2
        - 5480640 * K + 4838400)
        / (5760 * (K - 7) * (K - 6) * (K - 5) * (K - 4) * (K - 2) * (K - 1)) := by
      have h := hrec 7
      norm_num at h
      rw [step_val (v2 := p.eval 8) (y := 7) (c := 2) (v0 := p.eval 6) (v1 := p.eval 7) (by norm_num) n7
        (by linarith), v7, v6]
      field_simp; ring
    obtain ⟨u, hu, hKu⟩ : ∃ u : ℝ, 0 ≤ u ∧ K = 15 + u := ⟨K - 15, by linarith, by ring⟩
    have s6 : p.eval 6 < 0 := by
      rw [v6, hKu]
      apply div_neg_of_neg_of_pos
      · have : -(15 + u + 1) * (37 * (15 + u) ^ 3 - 635 * (15 + u) ^ 2 + 2712 * (15 + u) - 2880)
            = -(37 * u ^ 4 + 1622 * u ^ 3 + 25117 * u ^ 2 + 157992 * u + 316800) := by ring
        rw [this]; have : 0 < 37 * u ^ 4 + 1622 * u ^ 3 + 25117 * u ^ 2 + 157992 * u + 316800 := by
          positivity
        linarith
      · have a1 : 0 < 15 + u - 5 := by linarith
        have a2 : 0 < 15 + u - 4 := by linarith
        have a3 : 0 < 15 + u - 2 := by linarith
        have a4 : 0 < 15 + u - 1 := by linarith
        positivity
    have s8 : 0 < p.eval 8 := by
      rw [v8, hKu]
      apply div_pos
      · have : (15 + u + 1) * (887 * (15 + u) ^ 5 + 2578 * (15 + u) ^ 4 - 236245 * (15 + u) ^ 3
            + 1910544 * (15 + u) ^ 2 - 5480640 * (15 + u) + 4838400)
            = 887 * u ^ 6 + 83295 * u ^ 5 + 3019833 * u ^ 4 + 55323029 * u ^ 3
            + 546832284 * u ^ 2 + 2786374080 * u + 5748019200 := by ring
        rw [this]; positivity
      · have a0 : 0 < 15 + u - 7 := by linarith
        have a00 : 0 < 15 + u - 6 := by linarith
        have a1 : 0 < 15 + u - 5 := by linarith
        have a2 : 0 < 15 + u - 4 := by linarith
        have a3 : 0 < 15 + u - 2 := by linarith
        have a4 : 0 < 15 + u - 1 := by linarith
        positivity
    have s7 : p.eval 7 ≠ 0 := by
      rw [v7]
      refine div_ne_zero (mul_ne_zero (by linarith) (num7_even M)) ?_
      simp only [ne_eq, mul_eq_zero, not_or]
      exact ⟨⟨⟨⟨⟨by norm_num, n6⟩, n5⟩, n4⟩, n2⟩, n1⟩
    rcases lt_or_gt_of_ne s7 with h | h
    · exact frac_root_of_sign (y := 7) (by norm_num; exact mul_neg_of_neg_of_pos h s8)
    · exact frac_root_of_sign (y := 6) (by norm_num; exact mul_neg_of_neg_of_pos s6 h)

/-- **The equality case of the one-dimensional problem.** -/
theorem Design.tight (h : Design ((t + 2) ^ 2 / 4) t P κ) (ht : 1 ≤ t) :
    t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 5 := by
  rcases Nat.even_or_odd' t with ⟨s, rfl | rfl⟩
  · have e : (2 * s + 2) ^ 2 / 4 = s * (s + 2) + 1 := by
      have : (2 * s + 2) ^ 2 = 4 * (s * (s + 2) + 1) := by ring
      omega
    rw [e] at h
    by_contra hcon
    have hs2 : 2 ≤ s := by omega
    obtain ⟨x, hx, hx0⟩ := frac_root_even (m := s) rfl hs2
    exact (h.even (m := s) (by omega) (by nlinarith) le_rfl).2 rfl x hx hx0
  · have e : (2 * s + 1 + 2) ^ 2 / 4 = (s + 1) * (s + 1 + 1) := by
      have : (2 * s + 1 + 2) ^ 2 = 4 * ((s + 1) * (s + 1 + 1)) + 1 := by ring
      omega
    rw [e] at h
    by_contra hcon
    have hs3 : 3 ≤ s := by omega
    obtain ⟨x, hx, hx0⟩ := frac_root_odd (m := s + 1) rfl (by nlinarith)
    exact (h.odd (m := s + 1) (by omega) (by nlinarith) (by omega)).2 rfl x hx hx0

end AC
