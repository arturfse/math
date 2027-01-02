module

public import AC.Platonic

@[expose] public section

/-!
# The equality case of order five: the icosahedron
-/

namespace AC
open Matrix Polynomial ComplexConjugate

variable {N t : ℕ} {ψ : Fin (N + 1) → ℂ}

/-- Five applications of the raising operator. -/
lemma up_five {α β : ℂ} (hu : α * conj α + β * conj β = 1) {a : ℕ} (ha : a + 5 ≤ N) :
    Lad N (α ^ 2) (-β ^ 2) (-2 * α * β) ^ 5 *ᵥ col N α β a
      = (((N : ℂ) - a) * (N - a - 1) * (N - a - 2) * (N - a - 3) * (N - a - 4))
        • col N α β (a + 5) := by
  have s : ∀ v : Fin (N + 1) → ℂ, ∀ k : ℕ, Lad N (α ^ 2) (-β ^ 2) (-2 * α * β) ^ (k + 1) *ᵥ v
      = Lad N (α ^ 2) (-β ^ 2) (-2 * α * β) ^ k *ᵥ (Lad N (α ^ 2) (-β ^ 2) (-2 * α * β) *ᵥ v) := by
    intro v k; rw [pow_succ, mulVec_mulVec]
  rw [s, up_col hu (by omega), mulVec_smul, s, up_col hu (by omega), mulVec_smul, s,
    up_col hu (by omega), mulVec_smul, s, up_col hu (by omega), mulVec_smul, s,
    up_col hu (by omega), mulVec_smul, pow_zero, one_mulVec]
  simp only [smul_smul]
  congr 1; push_cast; ring

lemma up_five_top {α β : ℂ} (hu : α * conj α + β * conj β = 1) {a : ℕ} (ha : a + 1 = N) :
    Lad N (α ^ 2) (-β ^ 2) (-2 * α * β) ^ 5 *ᵥ col N α β a = 0 := by
  have h1 := up_col (N := N) hu (by omega : a < N)
  rw [ha] at h1
  rw [show (5 : ℕ) = 3 + 1 + 1 from rfl, pow_succ, ← mulVec_mulVec, h1, mulVec_smul, pow_succ,
    ← mulVec_mulVec, up_col_last, mulVec_zero, smul_zero]

/-- The phase relation for a state supported on the columns `1, 6, 11`. -/
lemma phase_relation {ψ : Fin (12 + 1) → ℂ} {α β b1 b6 b11 : ℂ}
    (hu : α * conj α + β * conj β = 1)
    (hψ : ψ = b1 • col 12 α β 1 + b6 • col 12 α β 6 + b11 • col 12 α β 11)
    (h0 : star ψ ⬝ᵥ (Lad 12 (α ^ 2) (-β ^ 2) (-2 * α * β) ^ 5 *ᵥ ψ) = 0) :
    conj b6 * b1 + conj b11 * b6 = 0 := by
  have u1 := up_five (N := 12) hu (a := 1) (by norm_num)
  have u6 := up_five (N := 12) hu (a := 6) (by norm_num)
  have u11 := up_five_top (N := 12) hu (a := 11) (by norm_num)
  have n1 : (((12 : ℕ) : ℂ) - ((1 : ℕ) : ℂ)) * (((12 : ℕ) : ℂ) - ((1 : ℕ) : ℂ) - 1)
      * (((12 : ℕ) : ℂ) - ((1 : ℕ) : ℂ) - 2) * (((12 : ℕ) : ℂ) - ((1 : ℕ) : ℂ) - 3)
      * (((12 : ℕ) : ℂ) - ((1 : ℕ) : ℂ) - 4) = 55440 := by norm_num
  have n6 : (((12 : ℕ) : ℂ) - ((6 : ℕ) : ℂ)) * (((12 : ℕ) : ℂ) - ((6 : ℕ) : ℂ) - 1)
      * (((12 : ℕ) : ℂ) - ((6 : ℕ) : ℂ) - 2) * (((12 : ℕ) : ℂ) - ((6 : ℕ) : ℂ) - 3)
      * (((12 : ℕ) : ℂ) - ((6 : ℕ) : ℂ) - 4) = 720 := by norm_num
  rw [n1] at u1; rw [n6] at u6
  have o16 := col_orth (N := 12) hu (a := 1) (b := 6) (by norm_num) (by norm_num) (by norm_num)
  have o116 := col_orth (N := 12) hu (a := 11) (b := 6) (by norm_num) (by norm_num) (by norm_num)
  have o111 := col_orth (N := 12) hu (a := 1) (b := 11) (by norm_num) (by norm_num) (by norm_num)
  have o611 := col_orth (N := 12) hu (a := 6) (b := 11) (by norm_num) (by norm_num) (by norm_num)
  have e1 : Lad 12 (α ^ 2) (-β ^ 2) (-2 * α * β) ^ 5 *ᵥ ψ
      = (b1 * 55440) • col 12 α β 6 + (b6 * 720) • col 12 α β 11 := by
    rw [hψ, mulVec_add, mulVec_add, mulVec_smul, mulVec_smul, mulVec_smul, u1, u6, u11, smul_smul,
      smul_smul, smul_zero, add_zero]
  have e6 : star ψ ⬝ᵥ col 12 α β 6 = conj b6 * len 12 α β 6 := by
    rw [hψ]
    simp only [star_add, star_smul, add_dotProduct, smul_dotProduct, o16, o116, len_eq,
      smul_eq_mul, Complex.star_def]
    ring
  have e11 : star ψ ⬝ᵥ col 12 α β 11 = conj b11 * len 12 α β 11 := by
    rw [hψ]
    simp only [star_add, star_smul, add_dotProduct, smul_dotProduct, o111, o611, len_eq,
      smul_eq_mul, Complex.star_def]
    ring
  rw [e1, dotProduct_add, dotProduct_smul, dotProduct_smul, e6, e11, smul_eq_mul, smul_eq_mul] at h0
  have l6 := len_formula (N := 12) hu (a := 6) (by norm_num)
  have l11 := len_formula (N := 12) hu (a := 11) (by norm_num)
  have c6 : Nat.choose 12 6 = 924 := by decide
  have c11 : Nat.choose 12 11 = 12 := by decide
  rw [c6] at l6; rw [c11] at l11
  have l6' : (len 12 α β 6 : ℂ) * 924 = len 12 α β 0 := by exact_mod_cast l6
  have l11' : (len 12 α β 11 : ℂ) * 12 = len 12 α β 0 := by exact_mod_cast l11
  have l0' : (len 12 α β 0 : ℂ) ≠ 0 := by
    exact_mod_cast (len_pos (N := 12) hu (a := 0) (by norm_num)).ne'
  have : (60 * (len 12 α β 0 : ℂ)) * (conj b6 * b1 + conj b11 * b6) = 0 := by
    linear_combination h0 - 60 * (conj b6 * b1) * l6' - 60 * (conj b11 * b6) * l11'
  exact (mul_eq_zero.mp this).resolve_left (mul_ne_zero (by norm_num) l0')

/-- **Order five**: regular icosahedron. -/
theorem unique_five {ψ : Fin (12 + 1) → ℂ} (h : Anticoherent 12 5 ψ) : IsRotated 12 f12 ψ := by
  obtain ⟨α, β, hu, b, κ, hκ, b0, hψ, hE⟩ := h.expansion (by norm_num)
  have hk := kill_support hu b0 hE ((X - C 1) * (X - C 6) ^ 2 * (X - C 11) ^ 2)
    (by compute_degree) (by simp [Fin.sum_univ_succ]; norm_num)
    (fun a h1 _ => by
      have : (1 : ℝ) ≤ a := by exact_mod_cast h1
      simp only [eval_mul, eval_sub, eval_X, eval_C, eval_pow]
      exact mul_nonneg (mul_nonneg (by linarith) (sq_nonneg _)) (sq_nonneg _))
  have b2 : b 2 = 0 := hk 2 (by norm_num) (by norm_num) (by norm_num)
  have b3 : b 3 = 0 := hk 3 (by norm_num) (by norm_num) (by norm_num)
  have b4 : b 4 = 0 := hk 4 (by norm_num) (by norm_num) (by norm_num)
  have b5 : b 5 = 0 := hk 5 (by norm_num) (by norm_num) (by norm_num)
  have b7 : b 7 = 0 := hk 7 (by norm_num) (by norm_num) (by norm_num)
  have b8 : b 8 = 0 := hk 8 (by norm_num) (by norm_num) (by norm_num)
  have b9 : b 9 = 0 := hk 9 (by norm_num) (by norm_num) (by norm_num)
  have b10 : b 10 = 0 := hk 10 (by norm_num) (by norm_num) (by norm_num)
  have b12 : b 12 = 0 := hk 12 (by norm_num) (by norm_num) (by norm_num)
  -- weights
  have m0 := hE (C 1) (by rw [natDegree_C]; norm_num)
  have m1 := hE X (natDegree_X_le.trans (by norm_num))
  have m2 := hE (X ^ 2) ((natDegree_X_pow_le 2).trans (by norm_num))
  simp [Fin.sum_univ_succ, b0, b2, b3, b4, b5, b7, b8, b9, b10, b12] at m0 m1 m2
  norm_num at m0 m1 m2
  have l1 := len_formula (N := 12) hu (a := 1) (by norm_num)
  have l6 := len_formula (N := 12) hu (a := 6) (by norm_num)
  have l11 := len_formula (N := 12) hu (a := 11) (by norm_num)
  have c1 : Nat.choose 12 1 = 12 := by decide
  have c6 : Nat.choose 12 6 = 924 := by decide
  have c11 : Nat.choose 12 11 = 12 := by decide
  rw [c1] at l1; rw [c6] at l6; rw [c11] at l11; push_cast at l1 l6 l11
  have l0 : 0 < len 12 α β 0 := len_pos hu (by norm_num)
  have q1 : Complex.normSq (b 1) * len 12 α β 0 = 1092 / 25 * κ := by rw [← l1]; linarith
  have q6 : Complex.normSq (b 6) * len 12 α β 0 = 132132 / 25 * κ := by rw [← l6]; linarith
  have hb1 : b 1 ≠ 0 := by intro e; rw [e] at q1; simp at q1; linarith
  have hb6 : b 6 ≠ 0 := by intro e; rw [e] at q6; simp at q6; linarith
  have h61 : Complex.normSq (b 6) = 121 * Complex.normSq (b 1) := by
    have : (Complex.normSq (b 6) - 121 * Complex.normSq (b 1)) * len 12 α β 0 = 0 := by linarith
    linarith [(mul_eq_zero.mp this).resolve_right l0.ne']
  -- phases, from the fifth power of the raising operator
  have hψ3 : ψ = b 1 • col 12 α β 1 + b 6 • col 12 α β 6 + b 11 • col 12 α β 11 := by
    conv_lhs => rw [hψ]
    simp [Fin.sum_univ_succ, b0, b2, b3, b4, b5, b7, b8, b9, b10, b12]
    abel
  have hrel : conj (b 6) * b 1 + conj (b 11) * b 6 = 0 :=
    phase_relation hu hψ3 (h.odd_moment (k := 5) (by norm_num) le_rfl ⟨2, by norm_num⟩ _ _ _)
  -- choice of the phase
  set c : ℂ := b 6 / 11 with hc
  have hc6 : b 6 = 11 * c := by rw [hc]; field_simp
  have hc0 : c ≠ 0 := div_ne_zero hb6 (by norm_num)
  have hnc : Complex.normSq c = Complex.normSq (b 1) := by
    rw [hc, map_div₀, h61]; norm_num [Complex.normSq_ofNat]
  obtain ⟨ζ, hζ10, hζ⟩ := exists_phase (w := c / b 1) (normSq_unit_of_eq hb1 hnc) (n := 10)
    (by norm_num)
  have hζ10' : ζ ^ 10 * b 1 = c := by rw [hζ10]; field_simp
  have h11 : b 11 = -(c * ζ ^ 10) := by
    have k11 : conj (11 : ℂ) = 11 := by exact_mod_cast Complex.conj_ofReal 11
    have hr : conj c * b 1 + conj (b 11) * c = 0 := by
      have h1 : (11 : ℂ) * (conj c * b 1 + conj (b 11) * c) = 0 := by
        rw [← hrel, hc6, map_mul, k11]; ring
      exact (mul_eq_zero.mp h1).resolve_left (by norm_num)
    have hr' := congrArg conj hr
    simp only [map_add, map_mul, Complex.conj_conj, map_zero] at hr'
    -- `c * conj b₁ + b₁₁ * conj c = 0` and `|c| = |b₁|`
    have hn : c * conj c = b 1 * conj (b 1) := by
      rw [mul_comm c, mul_comm (b 1), ← Complex.normSq_eq_conj_mul_self,
        ← Complex.normSq_eq_conj_mul_self, hnc]
    have hcc : conj c ≠ 0 := by simpa using hc0
    have : conj c * (b 11 + c * ζ ^ 10) = 0 := by
      have h2 : b 1 * (conj c * (b 11 + c * ζ ^ 10)) = 0 := by
        linear_combination b 1 * hr' + c * conj c * hζ10' + c * hn
      exact (mul_eq_zero.mp h2).resolve_left hb1
    linear_combination (mul_eq_zero.mp this).resolve_left hcc
  have pw : ∀ n : ℕ, (ζ * conj ζ) ^ n = 1 := fun n => by rw [hζ, one_pow]
  refine isRotated_of_phase (ζ := ζ) (c := c) hu hζ hc0 hψ fun a => ?_
  fin_cases a
  · simp [f12, b0]
  · have e : b 1 = c * (ζ * conj ζ ^ 11) := by
      linear_combination (-(b 1)) * pw 11 + (ζ * conj ζ ^ 11) * hζ10'
    simpa [f12] using e
  · simp [f12, b2]
  · simp [f12, b3]
  · simp [f12, b4]
  · simp [f12, b5]
  · have e : b 6 = c * 11 * (ζ ^ 6 * conj ζ ^ 6) := by
      linear_combination hc6 - 11 * c * pw 6
    simpa [f12] using e
  · simp [f12, b7]
  · simp [f12, b8]
  · simp [f12, b9]
  · simp [f12, b10]
  · have e : b 11 = -(c * (ζ ^ 11 * conj ζ)) := by
      linear_combination h11 + c * ζ ^ 10 * hζ
    simpa [f12] using e
  · simp [f12, b12]

end AC
