module

public import AC.Average
public import AC.Star
public import AC.Tight1D

@[expose] public section

/-!
# The bound and the necessary condition for equality
-/

namespace AC
open Matrix Polynomial ComplexConjugate

variable {N t : ℕ} {ψ : Fin (N + 1) → ℂ}

/-- Expansion of a polynomial in powers of `x - b`. -/
lemma eval_shift (g : ℝ[X]) (b : ℝ) {d : ℕ} (hg : g.natDegree ≤ d) (x : ℝ) :
    g.eval x = ∑ k ∈ Finset.range (d + 1), (g.comp (X + C b)).coeff k * (x - b) ^ k := by
  have h1 : (g.comp (X + C b)).natDegree < d + 1 := by
    rw [natDegree_comp, natDegree_X_add_C, mul_one]; omega
  rw [← eval_eq_sum_range' h1 (x - b), eval_comp]
  simp

/-- Two weights with equal moments in `x - b` up to order `t` agree on polynomials of degree at
most `t`. -/
lemma sum_eq_of_moments {n : ℕ} (P Q : Fin n → ℝ) (b : ℝ)
    (h : ∀ k ≤ t, ∑ a : Fin n, P a * ((a : ℕ) - b) ^ k = ∑ a : Fin n, Q a * ((a : ℕ) - b) ^ k)
    (g : ℝ[X]) (hg : g.natDegree ≤ t) :
    ∑ a : Fin n, P a * g.eval ((a : ℕ) : ℝ) = ∑ a : Fin n, Q a * g.eval ((a : ℕ) : ℝ) := by
  have e : ∀ R : Fin n → ℝ, ∑ a : Fin n, R a * g.eval ((a : ℕ) : ℝ)
      = ∑ k ∈ Finset.range (t + 1), (g.comp (X + C b)).coeff k
          * ∑ a : Fin n, R a * ((a : ℕ) - b) ^ k := by
    intro R
    simp only [eval_shift g b hg, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun a _ => by ring
  rw [e P, e Q]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [h k (by simpa [Nat.lt_succ_iff] using hk)]

/-- Total weight. -/
noncomputable def nrm (ψ : Fin (N + 1) → ℂ) : ℝ := ∑ a, Complex.normSq (ψ a)

lemma nrm_pos (h : ψ ≠ 0) : 0 < nrm ψ := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp h
  exact Finset.sum_pos' (fun i _ => Complex.normSq_nonneg _)
    ⟨i, Finset.mem_univ i, Complex.normSq_pos.mpr (by simpa using hi)⟩

/-- The distribution `|ψ_a|²` integrates polynomials of degree at most `t` like the uniform one. -/
lemma Anticoherent.uniform (h : Anticoherent N t ψ) (g : ℝ[X]) (hg : g.natDegree ≤ t) :
    ∑ a : Fin (N + 1), Complex.normSq (ψ a) * g.eval ((a : ℕ) : ℝ)
      = nrm ψ / (N + 1) * ∑ a : Fin (N + 1), g.eval ((a : ℕ) : ℝ) := by
  set κ := nrm ψ / (N + 1) with hκ
  have hN : (0 : ℝ) < N + 1 := by positivity
  set L : (ℝ → ℝ) → ℝ := fun f => ∑ a : Fin (N + 1), Complex.normSq (ψ a) * f (a : ℕ)
    - κ * ∑ a : Fin (N + 1), f (a : ℕ) with hL
  have hadd : ∀ f g : ℝ → ℝ, L (fun y => f y + g y) = L f + L g := by
    intro f g; simp only [hL, mul_add, Finset.sum_add_distrib]; ring
  have hsmul : ∀ (r : ℝ) (f : ℝ → ℝ), L (fun y => r * f y) = r * L f := by
    intro r f; simp only [hL, mul_sub, Finset.mul_sum]
    congr 1 <;> exact Finset.sum_congr rfl fun a _ => by ring
  -- `T`-images are killed by the first sum
  have hU : ∀ k ≤ t, ∑ a : Fin (N + 1), Complex.normSq (ψ a) * T 1 N (ff k) (a : ℕ) = 0 := by
    intro k hk
    have e : ∀ x : ℝ, T 1 N (ff k) x = ∑ i ∈ Finset.range (k + 1),
        ((descPochhammer ℝ k).comp (X + C ((N : ℝ) / 2))).coeff i
          * T 1 N (fun x => (x - (N : ℝ) / 2) ^ i) x := by
      intro x
      have e1 : ∀ y, ff k y = ∑ i ∈ Finset.range (k + 1),
          ((descPochhammer ℝ k).comp (X + C ((N : ℝ) / 2))).coeff i * (y - (N : ℝ) / 2) ^ i :=
        fun y => eval_shift _ _ (descPochhammer_natDegree ℝ k).le y
      unfold T
      rw [e1 x, e1 (x + 1), e1 (x - 1), ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
        Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    simp only [e, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun i hi => ?_
    have hi' : i ≤ t := by have := Finset.mem_range.mp hi; omega
    have h0 : ∑ a : Fin (N + 1), Complex.normSq (ψ a)
        * T 1 N (fun x => (x - (N : ℝ) / 2) ^ i) (a : ℕ) = 0 := by
      rcases Nat.eq_zero_or_pos i with rfl | h1
      · exact Finset.sum_eq_zero fun a _ => by simp [T]
      · exact h.T_sum h1 hi'
    calc _ = ((descPochhammer ℝ k).comp (X + C ((N : ℝ) / 2))).coeff i * ∑ a : Fin (N + 1),
          Complex.normSq (ψ a) * T 1 N (fun x => (x - (N : ℝ) / 2) ^ i) (a : ℕ) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ => by ring
      _ = 0 := by rw [h0, mul_zero]
  -- and by the second one
  have hV : ∀ f : ℝ → ℝ, ∑ a : Fin (N + 1), T 1 N f (a : ℕ) = 0 := by
    intro f
    have h1 := T_symm 1 N (fun _ => 1) (fun x => by ring) f (fun _ => 1) (N + 1)
    have h2 : ∀ x : ℝ, T 1 N (fun _ => (1 : ℝ)) x = 0 := by intro x; simp [T]
    simp only [h2] at h1
    rw [Finset.sum_range] at h1
    push_cast at h1
    have h3 : ∑ a : Fin (N + 1), T 1 N f (a : ℕ)
        = ∑ a : Fin (N + 1), (1 * (T 1 N f (a : ℕ) * 1) - 1 * (f (a : ℕ) * 0)) :=
      Finset.sum_congr rfl fun a _ => by ring
    rw [h3, h1]; ring
  have hk : ∀ k ≤ t, L (ff k) = 0 := by
    intro k
    induction k with
    | zero =>
      intro _
      simp only [hL, ff_zero, mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      rw [hκ, nrm]; push_cast; field_simp; ring
    | succ k ih =>
      intro hk
      have h0 := ih (by omega)
      have h1 : L (T 1 N (ff (k + 1))) = 0 := by
        have a1 := hU (k + 1) hk
        have a2 := hV (ff (k + 1))
        simp only [hL]; rw [a1, a2]; ring
      have h2 : L (T 1 N (ff (k + 1)))
          = ((k : ℝ) + 1) * (k + 1 + 1) * L (ff (k + 1)) - (k + 1) ^ 2 * (N - k) * L (ff k) := by
        have e : T 1 N (ff (k + 1)) = fun y => (fun z => ((k : ℝ) + 1) * (k + 1 + 1) * ff (k + 1) z) y
            + (fun z => -((k + 1) ^ 2 * ((N : ℝ) - k)) * ff k z) y := by
          funext y; rw [T_ff_succ]; ring
        have h3 := hadd (fun z => ((k : ℝ) + 1) * (k + 1 + 1) * ff (k + 1) z)
          (fun z => -((k + 1) ^ 2 * ((N : ℝ) - k)) * ff k z)
        have h4 := hsmul (((k : ℝ) + 1) * (k + 1 + 1)) (ff (k + 1))
        have h5 := hsmul (-((k + 1) ^ 2 * ((N : ℝ) - k))) (ff k)
        calc L (T 1 N (ff (k + 1))) = _ := congrArg L e
          _ = _ := h3
          _ = _ := by rw [h4, h5]; ring
      rw [h1, h0, mul_zero, sub_zero] at h2
      exact (mul_eq_zero.mp h2.symm).resolve_left (by positivity)
  have := span_ff L hadd hsmul t hk g hg
  simp only [hL] at this
  linarith

/-- An anticoherent state produces a one-dimensional design. -/
theorem Anticoherent.design (h : Anticoherent N t ψ) (hN : 1 ≤ N) :
    ∃ (P : ℕ → ℝ) (κ : ℝ), Design N t P κ := by
  obtain ⟨x, y, z, hu, P, hP, hP0, hPk⟩ := exists_star_weights hN ψ
  have hmom : ∀ k ≤ t, ∑ a : Fin (N + 1), P a * (((a : ℕ) : ℝ) - (N : ℝ) / 2) ^ k
      = ∑ a : Fin (N + 1), Complex.normSq (ψ a) * (((a : ℕ) : ℝ) - (N : ℝ) / 2) ^ k := by
    intro k hk
    have hz : star ψ ⬝ᵥ (Jz N ^ k *ᵥ ψ) = ∑ a : Fin (N + 1),
        (Complex.normSq (ψ a) : ℂ) * (((a : ℕ) : ℂ) - (N : ℂ) / 2) ^ k := by
      rw [Jz_eq, diagonal_pow]
      simp only [dotProduct, mulVec_diagonal, Pi.star_apply, Pi.pow_apply]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Complex.normSq_eq_conj_mul_self, Complex.star_def]; ring
    have he : star ψ ⬝ᵥ (nJ N x y z ^ k *ᵥ ψ) = star ψ ⬝ᵥ (Jz N ^ k *ᵥ ψ) := by
      rcases Nat.eq_zero_or_pos k with rfl | hk1
      · simp
      · obtain ⟨c, hc⟩ := h.2 k hk1 hk
        rw [hc x y z hu, ← hc 0 0 1 (by norm_num)]
        congr 3; simp [nJ]
    rw [hPk k, hz] at he
    apply Complex.ofReal_injective
    push_cast
    exact he
  have hsum : ∀ g : ℝ[X], g.natDegree ≤ t → ∑ a : Fin (N + 1), P a * g.eval ((a : ℕ) : ℝ)
      = nrm ψ / (N + 1) * ∑ a : Fin (N + 1), g.eval ((a : ℕ) : ℝ) := by
    intro g hg
    rw [sum_eq_of_moments P (fun a => Complex.normSq (ψ a)) ((N : ℝ) / 2) hmom g hg,
      h.uniform g hg]
  refine ⟨fun a => if ha : a < N + 1 then P ⟨a, ha⟩ else 0, nrm ψ / (N + 1), ?_, ?_, ?_, ?_⟩
  · intro a; split_ifs
    · exact hP _
    · exact le_rfl
  · simpa using hP0
  · exact div_pos (nrm_pos h.1) (by positivity)
  · intro g hg
    rw [Finset.sum_range, Finset.sum_range, ← hsum g hg]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [dite_eq_left a.2]

/-- **Lower bound on the spin.** A nonzero spin-`N/2` state that is anticoherent to order `t ≥ 1`
satisfies `⌊(t+2)²/4⌋ ≤ N`. -/
theorem anticoherent_bound (hN : 1 ≤ N) (ht : 1 ≤ t) (h : Anticoherent N t ψ) :
    (t + 2) ^ 2 / 4 ≤ N := by
  obtain ⟨P, κ, hD⟩ := h.design hN
  exact hD.bound hN ht

/-- **Equality case, necessity.** -/
theorem tight_necessary {t : ℕ} (ht : 1 ≤ t) {ψ : Fin ((t + 2) ^ 2 / 4 + 1) → ℂ}
    (h : Anticoherent ((t + 2) ^ 2 / 4) t ψ) : t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 5 := by
  have hN : 1 ≤ (t + 2) ^ 2 / 4 := by
    have : 9 ≤ (t + 2) ^ 2 := by nlinarith
    omega
  obtain ⟨P, κ, hD⟩ := h.design hN
  exact hD.tight ht

end AC
