module

public import AC.Frame
public import AC.Weights
public import Mathlib.Algebra.Order.Ring.Star

@[expose] public section

/-!
# A direction in which the lowest amplitude vanishes (a Majorana star)
-/

namespace AC
open Matrix Polynomial ComplexConjugate

variable {N : ℕ}

/-- The matrix whose columns are the normalised coefficient vectors of `frm α β a (N-a)`. -/
noncomputable def Wm (N : ℕ) (α β : ℂ) : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ :=
  Matrix.of fun i a => (S N i : ℂ) * (frm α β a (N - a)).coeff i

lemma Wm_eigen {α β : ℂ} (h : α * conj α + β * conj β = 1) :
    Lad N (α * conj β) (conj α * β) (α * conj α - β * conj β) * Wm N α β
      = Wm N α β * diagonal fun a : Fin (N + 1) => ((((a : ℕ) : ℝ) - (N : ℝ) / 2 : ℝ) : ℂ) := by
  ext i a
  have ha : (a : ℕ) + (N - a) = N := by omega
  have hv : ∀ i, N < i → (frm α β a (N - a)).coeff i = 0 := fun i hi =>
    coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (frm_natDegree_le α β a (N - a)) (by omega))
  have h1 := congrFun (Lad_mulVec (N := N) (α * conj β) (conj α * β) (α * conj α - β * conj β) hv) i
  rw [mul_diagonal]
  have h2 : (Lad N (α * conj β) (conj α * β) (α * conj α - β * conj β) * Wm N α β) i a
      = (Lad N (α * conj β) (conj α * β) (α * conj α - β * conj β) *ᵥ
          fun b : Fin (N + 1) => (S N b : ℂ) * (frm α β a (N - a)).coeff b) i := rfl
  rw [h2, h1, stp_frm h ha]
  simp only [Wm, Matrix.of_apply]
  push_cast; ring

lemma Wm_ne_zero {α β : ℂ} (h : α * conj α + β * conj β = 1) (a : Fin (N + 1)) :
    ∃ i, Wm N α β i a ≠ 0 := by
  by_contra hcon
  push Not at hcon
  refine frm_ne_zero h a (N - a) ?_
  ext i
  rw [coeff_zero]
  rcases Nat.lt_or_ge N i with hi | hi
  · exact coeff_eq_zero_of_natDegree_lt
      (lt_of_le_of_lt (frm_natDegree_le α β a (N - a)) (by omega))
  · have h1 := hcon ⟨i, by omega⟩
    simp only [Wm, Matrix.of_apply] at h1
    exact (mul_eq_zero.mp h1).resolve_left (by exact_mod_cast (S_pos (N := N) i).ne')

lemma frm_zero_coeff (α β : ℂ) (i : ℕ) (hi : i ≤ N) :
    (frm α β 0 N).coeff i = (N.choose i : ℂ) * conj α ^ (N - i) * (-conj β) ^ i := by
  have e : frm α β 0 N = ∑ m ∈ Finset.range (N + 1),
      C ((N.choose m : ℂ) * conj α ^ (N - m) * (-conj β) ^ m) * X ^ m := by
    unfold frm
    have e1 : C (conj α) - C (conj β) * X = C (-conj β) * X + C (conj α) := by
      rw [map_neg]; ring
    rw [pow_zero, one_mul, e1, add_pow]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [mul_pow]; simp only [map_mul, map_pow, map_natCast]; ring
  rw [e, finsetSum_coeff, Finset.sum_eq_single i]
  · rw [coeff_C_mul, coeff_X_pow]; simp
  · intro b _ hb; rw [coeff_C_mul, coeff_X_pow, ite_eq_right (Ne.symm hb), mul_zero]
  · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h

/-- Every state has a direction in which its lowest amplitude vanishes. -/
lemma exists_star (hN : 1 ≤ N) (ψ : Fin (N + 1) → ℂ) :
    ∃ α β : ℂ, α * conj α + β * conj β = 1 ∧ ((Wm N α β)ᴴ *ᵥ ψ) 0 = 0 := by
  have key : ∀ α β : ℂ, ((Wm N α β)ᴴ *ᵥ ψ) 0
      = ∑ i : Fin (N + 1), (S N i : ℂ) * (N.choose i : ℂ) * ψ i * α ^ (N - i) * (-β) ^ (i : ℕ) := by
    intro α β
    simp only [mulVec, dotProduct, conjTranspose_apply, Wm, Matrix.of_apply, Fin.val_zero,
      Nat.sub_zero]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [frm_zero_coeff α β i (by omega)]
    simp only [Complex.star_def, map_mul, map_pow, map_neg, Complex.conj_conj, Complex.conj_ofReal,
      map_natCast]
    ring
  by_cases hψ : ψ (Fin.last N) = 0
  · refine ⟨0, 1, by simp, ?_⟩
    rw [key]
    refine Finset.sum_eq_zero fun i _ => ?_
    rcases Nat.lt_or_ge (i : ℕ) N with h | h
    · rw [zero_pow (by omega)]; ring
    · have : i = Fin.last N := Fin.ext (by simp; omega)
      rw [this, hψ]; ring
  · set Q : ℂ[X] := ∑ i : Fin (N + 1), C ((S N i : ℂ) * (N.choose i : ℂ) * ψ i * (-1) ^ (i : ℕ))
      * X ^ (i : ℕ) with hQ
    have hcoef : Q.coeff N = (S N N : ℂ) * ψ (Fin.last N) * (-1) ^ N := by
      rw [hQ, finsetSum_coeff, Finset.sum_eq_single (Fin.last N)]
      · rw [coeff_C_mul, coeff_X_pow]; simp
      · intro b _ hb
        rw [coeff_C_mul, coeff_X_pow, ite_eq_right, mul_zero]
        intro h; exact hb (Fin.ext (by simpa using h.symm))
      · simp
    have hne : Q.coeff N ≠ 0 := by
      rw [hcoef]
      exact mul_ne_zero (mul_ne_zero (by exact_mod_cast (S_pos (N := N) N).ne') hψ)
        (pow_ne_zero _ (by norm_num))
    have hdeg : 0 < Q.degree := by
      have h1 : (N : WithBot ℕ) ≤ Q.degree := le_degree_of_ne_zero hne
      exact lt_of_lt_of_le (by exact_mod_cast (by omega : 0 < N)) h1
    obtain ⟨r, hr⟩ := Complex.exists_root hdeg
    have hpos : 0 < 1 + Complex.normSq r := by linarith [Complex.normSq_nonneg r]
    set s : ℝ := (√(1 + Complex.normSq r))⁻¹ with hs
    have hs2 : s ^ 2 * (1 + Complex.normSq r) = 1 := by
      rw [hs, inv_pow, Real.sq_sqrt hpos.le]; exact inv_mul_cancel₀ hpos.ne'
    refine ⟨s, r * s, ?_, ?_⟩
    · have : ((s ^ 2 * (1 + Complex.normSq r) : ℝ) : ℂ) = 1 := by rw [hs2]; simp
      rw [← this]
      simp only [map_mul, Complex.conj_ofReal]
      push_cast
      rw [Complex.normSq_eq_conj_mul_self]; ring
    · rw [key]
      have h0 : Q.eval r = 0 := hr
      have : ∑ i : Fin (N + 1), (S N i : ℂ) * (N.choose i : ℂ) * ψ i * (s : ℂ) ^ (N - i)
          * (-(r * s)) ^ (i : ℕ) = (s : ℂ) ^ N * Q.eval r := by
        rw [hQ, eval_finsetSum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        have e : (s : ℂ) ^ N = (s : ℂ) ^ (N - i) * (s : ℂ) ^ (i : ℕ) := by
          rw [← pow_add]; congr 1; omega
        rw [e, eval_mul, eval_C, eval_pow, eval_X,
          show -(r * (s : ℂ)) = (-1) * r * s by ring, mul_pow, mul_pow]
        ring
      rw [this, h0, mul_zero]

/-- Spectral weights of `ψ` along a star direction: real unit vector `(x, y, z)`, weights `P ≥ 0`
with `P 0 = 0`. -/
lemma exists_star_weights (hN : 1 ≤ N) (ψ : Fin (N + 1) → ℂ) :
    ∃ x y z : ℝ, x ^ 2 + y ^ 2 + z ^ 2 = 1 ∧ ∃ P : Fin (N + 1) → ℝ, (∀ a, 0 ≤ P a) ∧ P 0 = 0 ∧
      ∀ k : ℕ, star ψ ⬝ᵥ (nJ N x y z ^ k *ᵥ ψ)
        = ∑ a : Fin (N + 1), (P a : ℂ) * (((a : ℕ) : ℂ) - (N : ℂ) / 2) ^ k := by
  obtain ⟨α, β, h, h0⟩ := exists_star hN ψ
  set p : ℂ := α * conj β with hp
  have hα : α * conj α = (Complex.normSq α : ℂ) := by
    rw [Complex.normSq_eq_conj_mul_self, mul_comm]
  have hβ : β * conj β = (Complex.normSq β : ℂ) := by
    rw [Complex.normSq_eq_conj_mul_self, mul_comm]
  have hsum : Complex.normSq α + Complex.normSq β = 1 := by
    rw [hα, hβ] at h; exact_mod_cast h
  have hpn : p.re ^ 2 + p.im ^ 2 = Complex.normSq α * Complex.normSq β := by
    rw [← Complex.normSq_conj β, ← Complex.normSq_mul, ← hp, Complex.normSq_apply]; ring
  refine ⟨2 * p.re, -2 * p.im, Complex.normSq α - Complex.normSq β, ?_, ?_⟩
  · have : (2 * p.re) ^ 2 + (-2 * p.im) ^ 2 = 4 * (Complex.normSq α * Complex.normSq β) := by
      rw [← hpn]; ring
    rw [this]
    linear_combination (Complex.normSq α + Complex.normSq β + 1) * hsum
  · have hL : nJ N (2 * p.re) (-2 * p.im) (Complex.normSq α - Complex.normSq β)
        = Lad N (α * conj β) (conj α * β) (α * conj α - β * conj β) := by
      rw [nJ_eq_Lad, hα, hβ]
      have e1 : (((2 * p.re : ℝ) : ℂ) - ((-2 * p.im : ℝ) : ℂ) * Complex.I) / 2 = α * conj β := by
        rw [← hp]; conv_rhs => rw [← Complex.re_add_im p]
        push_cast; ring
      have e2 : (((2 * p.re : ℝ) : ℂ) + ((-2 * p.im : ℝ) : ℂ) * Complex.I) / 2 = conj α * β := by
        have : conj α * β = conj p := by rw [hp]; simp
        rw [this]; conv_rhs => rw [← Complex.re_add_im (conj p)]
        simp only [Complex.conj_re, Complex.conj_im]; push_cast; ring
      rw [e1, e2]; push_cast; rfl
    have hH : (Lad N (α * conj β) (conj α * β) (α * conj α - β * conj β)).IsHermitian := by
      have := Lad_isHermitian (N := N) (α * conj β) (Complex.normSq α - Complex.normSq β)
      rw [hα, hβ]
      have e : conj (α * conj β) = conj α * β := by simp
      rw [e] at this; push_cast at this; exact this
    obtain ⟨P, hP, hP0, hPk⟩ := spectral_weights _ (Wm N α β) hH
      (fun a : Fin (N + 1) => ((a : ℕ) : ℝ) - (N : ℝ) / 2)
      (fun a b hab => Fin.ext (by
        have : ((a : ℕ) : ℝ) = (b : ℕ) := by simpa using hab
        exact_mod_cast this)) (Wm_eigen h) (Wm_ne_zero h) ψ
    refine ⟨P, hP, hP0 0 h0, fun k => ?_⟩
    rw [hL, hPk k]
    refine Finset.sum_congr rfl fun a _ => ?_
    push_cast; rfl

end AC
