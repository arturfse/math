module

public import AC.Gauss

@[expose] public section

/-!
# The bound and the equality case for the one-dimensional problem
-/

namespace AC
open Polynomial Finset

variable {N t M m : ℕ} {P : ℕ → ℝ} {κ : ℝ}

/-- Value of the eigenpolynomial at `1`. -/
lemma hahn_at_one (c : ℝ) (hmM : m ≤ M) :
    (M : ℝ) * (1 - (hahn c M m).eval 1) = m * (m + c) := by
  have h := hahn_eigen c M m (by exact_mod_cast hmM) 0
  unfold T at h
  simp only [hahn_eval_zero, zero_add, zero_mul, add_zero, sub_zero, one_mul, mul_one] at h
  linarith

/-- The recurrence for the values of the eigenpolynomial at the integers. -/
lemma hahn_rec (c : ℝ) (hmM : m ≤ M) (y : ℝ) :
    (y + 1) * (M - y) * ((hahn c M m).eval y - (hahn c M m).eval (y + 1))
      + y * (M + c - y) * ((hahn c M m).eval y - (hahn c M m).eval (y - 1))
      = m * (m + c) * (hahn c M m).eval y :=
  hahn_eigen c M m (by exact_mod_cast hmM) y

/-- Common core of the bound, for a weight polynomial `W`. -/
lemma Design.core (h : Design N t P κ) (c : ℝ) (hc : 0 < c) (W : ℝ[X])
    (hw : ∀ x, W.eval x * (M - x) = W.eval (x + 1) * (M + c - 1 - x))
    (hend : W.eval ((M : ℝ) + 1) * (c - 1) = 0)
    (hW : ∀ a ≤ N, 0 ≤ W.eval (a : ℝ)) (hW' : ∀ a ≤ M, 0 < W.eval (a : ℝ))
    (hN : ∀ a ≤ N, M < a → W.eval (a : ℝ) = 0) (hMN : M ≤ N)
    (hm : 1 ≤ m) (hmM : m ≤ M) (hdeg : W.natDegree + 2 * m - 1 ≤ t) :
    (m : ℝ) * (m + c) ≤ M ∧
      ((m : ℝ) * (m + c) = M → ∀ x : ℝ, (∀ a : ℕ, x ≠ a) → (hahn c M m).eval x ≠ 0) := by
  have hp0 : hahn c M m ≠ 0 := by
    intro h0
    have := hahn_eval_zero c M m
    rw [h0] at this; simp at this
  have horth : ∀ g : ℝ[X], g.natDegree < m → ∑ a ∈ range (N + 1),
      W.eval (a : ℝ) * (hahn c M m).eval (a : ℝ) * g.eval (a : ℝ) = 0 := by
    intro g hg
    rw [← hahn_orth c hc M m hmM (fun x => W.eval x) hw hend g hg]
    symm
    refine sum_subset (range_mono (by omega)) fun a ha ha' => ?_
    rw [hN a (by simpa [Nat.lt_succ_iff] using ha) (by simpa using ha')]; ring
  have h1 := hahn_at_one (m := m) c hmM
  have hM0 : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
  constructor
  · by_contra hlt
    push Not at hlt
    have hneg : (hahn c M m).eval 1 < 0 := by
      by_contra hge
      push Not at hge
      nlinarith
    have hcont : ContinuousOn (fun y => (hahn c M m).eval y) (Set.Icc 0 1) :=
      (hahn c M m).continuous.continuousOn
    have hiv := intermediate_value_Icc' (zero_le_one' ℝ) hcont
    obtain ⟨x, hx, hx0⟩ := hiv ⟨hneg.le, by simp [hahn_eval_zero]⟩
    have hx1 : x < 1 := lt_of_le_of_ne hx.2 fun e => by
      rw [e] at hx0; exact hneg.ne hx0
    exact hp0 (h.no_low_root W _ hW hW' hMN (hahn_natDegree_le c M m) hm (by omega) hdeg horth
      hx1 hx0)
  · intro heq x hx hx0
    have h10 : (hahn c M m).eval 1 = 0 := by
      have : (M : ℝ) * (hahn c M m).eval 1 = 0 := by linarith
      exact (mul_eq_zero.mp this).resolve_left hM0.ne'
    rcases Nat.lt_or_ge m 2 with h2 | h2
    · -- degree one: the only root is `1`
      obtain rfl : m = 1 := by omega
      have e := hahn_eval c M 1 x
      rw [hx0] at e
      have e1 := hahn_eval c M 1 1
      rw [h10] at e1
      simp only [sum_range_succ, range_zero, sum_empty, ff_zero, ff_succ, cf] at e e1
      have hx1 : x ≠ 1 := by simpa using hx 1
      norm_num at e e1
      have e2 : ((-c + -1) / (M : ℝ)) = -1 := by linarith
      rw [e2] at e
      exact hx1 (by linarith)
    · exact hp0 (h.no_frac_root W _ hW hW' hMN (hahn_natDegree_le c M m) h2 (by omega) hdeg horth
        h10 hx hx0)

/-- Odd order: weight `1`. -/
lemma Design.odd (h : Design N t P κ) (hm : 1 ≤ m) (hmN : m ≤ N) (hdeg : 2 * m - 1 ≤ t) :
    m * (m + 1) ≤ N ∧
      (m * (m + 1) = N → ∀ x : ℝ, (∀ a : ℕ, x ≠ a) → (hahn 1 N m).eval x ≠ 0) := by
  have := h.core (M := N) (m := m) 1 one_pos 1 (fun x => by simp) (by simp)
    (fun a _ => by simp) (fun a _ => by simp) (fun a h1 h2 => by omega) le_rfl hm hmN
    (by simpa using hdeg)
  exact ⟨by exact_mod_cast this.1, fun he => this.2 (by exact_mod_cast he)⟩

/-- Even order: weight `N - x`. -/
lemma Design.even (h : Design (M + 1) t P κ) (hm : 1 ≤ m) (hmM : m ≤ M) (hdeg : 2 * m ≤ t) :
    m * (m + 2) ≤ M ∧
      (m * (m + 2) = M → ∀ x : ℝ, (∀ a : ℕ, x ≠ a) → (hahn 2 M m).eval x ≠ 0) := by
  have hd : (C ((M : ℝ) + 1) - X).natDegree = 1 := by
    rw [← natDegree_neg, neg_sub, natDegree_X_sub_C]
  have := h.core (M := M) (m := m) 2 two_pos (C ((M : ℝ) + 1) - X)
    (fun x => by simp; ring) (by simp)
    (fun a ha => by
      have : (a : ℝ) ≤ M + 1 := by exact_mod_cast ha
      simp; linarith)
    (fun a ha => by
      have : (a : ℝ) ≤ M := by exact_mod_cast ha
      simp; linarith)
    (fun a h1 h2 => by
      obtain rfl : a = M + 1 := by omega
      simp) (Nat.le_succ M) hm hmM (by omega)
  exact ⟨by exact_mod_cast this.1, fun he => this.2 (by exact_mod_cast he)⟩

/-- **The one-dimensional bound.** -/
theorem Design.bound (h : Design N t P κ) (hN : 1 ≤ N) (ht : 1 ≤ t) : (t + 2) ^ 2 / 4 ≤ N := by
  have h2 : 2 ≤ N := by simpa using (h.odd (m := 1) le_rfl hN (by omega)).1
  rcases Nat.even_or_odd' t with ⟨s, rfl | rfl⟩
  · -- `t = 2 s`
    obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
    have e : (2 * s + 2) ^ 2 / 4 = s * (s + 2) + 1 := by
      have : (2 * s + 2) ^ 2 = 4 * (s * (s + 2) + 1) := by ring
      omega
    rw [e]
    by_contra hlt
    push Not at hlt
    rcases le_or_gt s M with hs | hs
    · have := (h.even (m := s) (by omega) hs le_rfl).1
      omega
    · have := (h.even (m := M) (by omega) le_rfl (by omega)).1
      nlinarith
  · -- `t = 2 s + 1`
    have e : (2 * s + 1 + 2) ^ 2 / 4 = (s + 1) * (s + 1 + 1) := by
      have : (2 * s + 1 + 2) ^ 2 = 4 * ((s + 1) * (s + 1 + 1)) + 1 := by ring
      omega
    rw [e]
    by_contra hlt
    push Not at hlt
    rcases le_or_gt (s + 1) N with hs | hs
    · have := (h.odd (m := s + 1) (by omega) hs (by omega)).1
      omega
    · have := (h.odd (m := N) (by omega) le_rfl (by omega)).1
      nlinarith

/-- A sign change between consecutive integers gives a root that is not a natural number. -/
lemma frac_root_of_sign {p : ℝ[X]} {y : ℕ} (h0 : p.eval (y : ℝ) * p.eval ((y : ℝ) + 1) < 0) :
    ∃ x : ℝ, (∀ a : ℕ, x ≠ a) ∧ p.eval x = 0 := by
  have hcont : ContinuousOn (fun z => p.eval z) (Set.uIcc (y : ℝ) (y + 1)) :=
    p.continuous.continuousOn
  have hmem : (0 : ℝ) ∈ Set.uIcc (p.eval (y : ℝ)) (p.eval ((y : ℝ) + 1)) := by
    rw [Set.mem_uIcc]
    rcases mul_neg_iff.mp h0 with h | h
    · right; exact ⟨h.2.le, h.1.le⟩
    · left; exact ⟨h.1.le, h.2.le⟩
  obtain ⟨x, hx, hx0⟩ := intermediate_value_uIcc hcont hmem
  rw [Set.uIcc_of_le (by linarith)] at hx
  refine ⟨x, fun a ha => ?_, hx0⟩
  simp only at hx0
  subst ha
  have h1 : y ≤ a := by exact_mod_cast hx.1
  have h2 : a ≤ y + 1 := by exact_mod_cast hx.2
  rcases Nat.lt_or_ge y a with h3 | h3
  · obtain rfl : a = y + 1 := by omega
    push_cast at hx0; rw [hx0] at h0; simp at h0
  · obtain rfl : a = y := by omega
    rw [hx0] at h0; simp at h0

end AC
