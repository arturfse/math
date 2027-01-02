module

public import AC.Unique
public import Mathlib.Tactic.ComputeDegree

@[expose] public section

/-!
# The equality case: only the Platonic states
-/

namespace AC
open Matrix Polynomial ComplexConjugate

variable {N t : ℕ} {ψ : Fin (N + 1) → ℂ}

/-- `ψ` is a nonzero multiple of the state with coefficient sequence `f`, written in the frame
`(α X + β, ᾱ - β̄ X)`, i.e. a rotated copy of that state. -/
def IsRotated (N : ℕ) (f : ℕ → ℂ) (ψ : Fin (N + 1) → ℂ) : Prop :=
  ∃ c : ℂ, c ≠ 0 ∧ ∃ α β : ℂ, α * conj α + β * conj β = 1 ∧
    ψ = ∑ a : Fin (N + 1), (c * f a) • col N α β a

/-- Passing to a frame rotated about its axis. -/
lemma isRotated_of_phase {f b : ℕ → ℂ} {α β ζ c : ℂ} (hu : α * conj α + β * conj β = 1)
    (hζ : ζ * conj ζ = 1) (hc : c ≠ 0) (hψ : ψ = ∑ a : Fin (N + 1), b a • col N α β a)
    (hb : ∀ a : Fin (N + 1), b a = c * f a * (ζ ^ (a : ℕ) * conj ζ ^ (N - a))) :
    IsRotated N f ψ := by
  refine ⟨c, hc, ζ * α, ζ * β, unit_phase hu hζ, ?_⟩
  rw [hψ]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [col_phase, smul_smul, hb]

/-- A nonnegative polynomial with zero mean forces the coefficients to vanish off its zeros. -/
lemma kill_support {α β : ℂ} (hu : α * conj α + β * conj β = 1) {b : ℕ → ℂ} {κ : ℝ}
    (b0 : b 0 = 0)
    (hE : ∀ g : ℝ[X], g.natDegree ≤ t → ∑ a : Fin (N + 1),
        Complex.normSq (b a) * len N α β a * g.eval ((a : ℕ) : ℝ)
          = κ * ∑ a : Fin (N + 1), g.eval ((a : ℕ) : ℝ))
    (g : ℝ[X]) (hdeg : g.natDegree ≤ t) (hsum : ∑ a : Fin (N + 1), g.eval ((a : ℕ) : ℝ) = 0)
    (hnn : ∀ a : ℕ, 1 ≤ a → a ≤ N → 0 ≤ g.eval (a : ℝ)) :
    ∀ a : ℕ, 1 ≤ a → a ≤ N → g.eval (a : ℝ) ≠ 0 → b a = 0 := by
  have h1 := hE g hdeg
  rw [hsum, mul_zero] at h1
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg (fun a _ => by
    rcases Nat.eq_zero_or_pos (a : ℕ) with h0 | h0
    · rw [h0, b0]; simp
    · exact mul_nonneg (mul_nonneg (Complex.normSq_nonneg _) (len_pos hu (by omega)).le)
        (hnn a h0 (by omega)))).mp h1
  intro a ha haN hga
  have h3 := h2 ⟨a, by omega⟩ (Finset.mem_univ _)
  simp only at h3
  have h4 := (mul_eq_zero.mp h3).resolve_right hga
  exact Complex.normSq_eq_zero.mp ((mul_eq_zero.mp h4).resolve_right (len_pos hu haN).ne')

/-- A polynomial identity in a parameter extends from real to complex values. -/
lemma complexify {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ) (φ : Fin n → ℂ) (k : ℕ)
    (h : ∀ s : ℝ, star φ ⬝ᵥ ((A + (s : ℂ) • B) ^ k *ᵥ φ) = 0) (s : ℂ) :
    star φ ⬝ᵥ ((A + s • B) ^ k *ᵥ φ) = 0 := by
  set M : Matrix (Fin n) (Fin n) ℂ[X] := Matrix.of fun i j => C (A i j) + X * C (B i j) with hM
  have hev : ∀ s : ℂ, (evalRingHom s).mapMatrix M = A + s • B := by
    intro s; ext i j
    simp only [hM, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, coe_evalRingHom,
      eval_add, eval_mul, eval_C, eval_X, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  set F : ℂ[X] := ∑ i, ∑ j, C (conj (φ i) * φ j) * (M ^ k) i j with hF
  have hFe : ∀ s : ℂ, F.eval s = star φ ⬝ᵥ ((A + s • B) ^ k *ᵥ φ) := by
    intro s
    have h1 : ∀ i j, ((M ^ k) i j).eval s = ((A + s • B) ^ k) i j := by
      intro i j
      have h2 : (evalRingHom s).mapMatrix (M ^ k) = (A + s • B) ^ k := by rw [map_pow, hev]
      rw [← h2]; simp
    simp only [hF, eval_finsetSum, eval_mul, eval_C, h1, dotProduct, mulVec, Pi.star_apply,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [Complex.star_def]; ring
  have : F = 0 := by
    refine eq_of_infinite_eval_eq F 0 (Set.Infinite.mono ?_
      (Set.infinite_range_of_injective Complex.ofReal_injective))
    rintro _ ⟨r, rfl⟩
    change F.eval (r : ℂ) = (0 : ℂ[X]).eval (r : ℂ)
    rw [hFe, h r]; simp
  rw [← hFe, this]; simp

/-- Odd moments vanish for all complex directions. -/
lemma Anticoherent.odd_moment (h : Anticoherent N t ψ) {k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ t)
    (hodd : Odd k) (p q z : ℂ) : star ψ ⬝ᵥ (Lad N p q z ^ k *ᵥ ψ) = 0 := by
  obtain ⟨c, hc⟩ := h.2 k hk1 hk
  have hc0 : c = 0 := by
    have h1 := hc 0 0 1 (by norm_num)
    have h2 := hc 0 0 (-1) (by norm_num)
    have e : nJ N 0 0 (-1) = -nJ N 0 0 1 := by simp [nJ]
    rw [e, hodd.neg_pow, neg_mulVec, dotProduct_neg, h1] at h2
    have : (2 : ℂ) * c = 0 := by linear_combination -h2
    exact (mul_eq_zero.mp this).resolve_left two_ne_zero
  have real : ∀ x y z : ℝ, star ψ ⬝ᵥ (nJ N x y z ^ k *ᵥ ψ) = 0 := by
    intro x y z
    rcases eq_or_ne (x ^ 2 + y ^ 2 + z ^ 2) 0 with h0 | h0
    · have hx : x = 0 := by nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg z]
      have hy : y = 0 := by nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg z]
      have hz : z = 0 := by nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg z]
      have e : nJ N x y z = 0 := by rw [hx, hy, hz]; simp [nJ]
      rw [e, zero_pow (by omega)]; simp
    · have hpos : 0 < x ^ 2 + y ^ 2 + z ^ 2 := lt_of_le_of_ne (by positivity) h0.symm
      set r := √(x ^ 2 + y ^ 2 + z ^ 2) with hr
      have hr0 : r ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
      have hr2 : r ^ 2 = x ^ 2 + y ^ 2 + z ^ 2 := Real.sq_sqrt hpos.le
      have h1 := hc (x / r) (y / r) (z / r) (by field_simp; linarith)
      have e : nJ N x y z = (r : ℂ) • nJ N (x / r) (y / r) (z / r) := by
        have hr0' : (r : ℂ) ≠ 0 := by exact_mod_cast hr0
        simp only [nJ, smul_add, smul_smul]; push_cast
        rw [mul_div_cancel₀ _ hr0', mul_div_cancel₀ _ hr0', mul_div_cancel₀ _ hr0']
      rw [e, smul_pow, smul_mulVec, dotProduct_smul, h1, hc0, smul_zero]
  have cx : ∀ x y z : ℂ, star ψ ⬝ᵥ ((x • Jx N + y • Jy N + z • Jz N) ^ k *ᵥ ψ) = 0 := by
    have s1 : ∀ (x y : ℝ) (z : ℂ),
        star ψ ⬝ᵥ (((x : ℂ) • Jx N + (y : ℂ) • Jy N + z • Jz N) ^ k *ᵥ ψ) = 0 :=
      fun x y z => complexify _ _ ψ k (fun s => real x y s) z
    have s2 : ∀ (x : ℝ) (y z : ℂ),
        star ψ ⬝ᵥ (((x : ℂ) • Jx N + y • Jy N + z • Jz N) ^ k *ᵥ ψ) = 0 := by
      intro x y z
      have := complexify ((x : ℂ) • Jx N + z • Jz N) (Jy N) ψ k (fun s => by
        rw [← s1 x s z]; congr 3; abel) y
      rw [← this]; congr 3; abel
    intro x y z
    have := complexify (y • Jy N + z • Jz N) (Jx N) ψ k (fun s => by
      rw [← s2 s y z]; congr 3; abel) x
    rw [← this]; congr 3; abel
  have e : Lad N p q z = (p + q) • Jx N + (Complex.I * (p - q)) • Jy N + z • Jz N := by
    ext a b
    simp only [Lad, Jx, Jy, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
    linear_combination ((p - q) / 2 * (Jp N a b - (Jp N)ᴴ a b)) * Complex.I_sq
  rw [e]; exact cx _ _ _

lemma normSq_unit_of_eq {z w : ℂ} (hw : w ≠ 0) (h : Complex.normSq z = Complex.normSq w) :
    Complex.normSq (z / w) = 1 := by
  rw [map_div₀, h, div_self]; exact (Complex.normSq_pos.mpr hw).ne'

/-- **Order one**: antipodal pair. -/
theorem unique_one {ψ : Fin (2 + 1) → ℂ} (h : Anticoherent 2 1 ψ) : IsRotated 2 f2 ψ := by
  obtain ⟨α, β, hu, b, κ, hκ, b0, hψ, hE⟩ := h.expansion (by norm_num)
  have hk := kill_support hu b0 hE (X - C 1) (by compute_degree) (by simp [Fin.sum_univ_succ]; norm_num)
    (fun a h1 _ => by
      have : (1 : ℝ) ≤ a := by exact_mod_cast h1
      simp; linarith)
  have b2 : b 2 = 0 := hk 2 (by norm_num) le_rfl (by norm_num)
  have hc : b 1 ≠ 0 := by
    intro h1
    apply h.1; rw [hψ]
    simp [Fin.sum_univ_succ, b0, h1, b2]
  refine isRotated_of_phase (ζ := 1) (c := b 1) hu (by simp) hc hψ fun a => ?_
  fin_cases a <;> simp [f2, b0, b2]

/-- **Order two**: regular tetrahedron. -/
theorem unique_two {ψ : Fin (4 + 1) → ℂ} (h : Anticoherent 4 2 ψ) : IsRotated 4 f4 ψ := by
  obtain ⟨α, β, hu, b, κ, hκ, b0, hψ, hE⟩ := h.expansion (by norm_num)
  -- support `{1, 4}`
  have hz : Complex.normSq (b 2) * len 4 α β 2 = 0 ∧ Complex.normSq (b 3) * len 4 α β 3 = 0 := by
    have h1 := hE ((X - C 1) * (X - C 4)) (by compute_degree)
    simp [Fin.sum_univ_succ, b0] at h1
    norm_num at h1
    have p2 : 0 ≤ Complex.normSq (b 2) * len 4 α β 2 :=
      mul_nonneg (Complex.normSq_nonneg _) (len_pos hu (by norm_num)).le
    have p3 : 0 ≤ Complex.normSq (b 3) * len 4 α β 3 :=
      mul_nonneg (Complex.normSq_nonneg _) (len_pos hu (by norm_num)).le
    constructor <;> nlinarith
  have b2 : b 2 = 0 := Complex.normSq_eq_zero.mp
    ((mul_eq_zero.mp hz.1).resolve_right (len_pos hu (by norm_num)).ne')
  have b3 : b 3 = 0 := Complex.normSq_eq_zero.mp
    ((mul_eq_zero.mp hz.2).resolve_right (len_pos hu (by norm_num)).ne')
  -- weights
  have m0 := hE (C 1) (by rw [natDegree_C]; norm_num)
  have m1 := hE X (natDegree_X_le.trans (by norm_num))
  simp [Fin.sum_univ_succ, b0, b2, b3] at m0 m1
  norm_num at m0 m1
  have l1 := len_formula (N := 4) hu (a := 1) (by norm_num)
  have l4 := len_formula (N := 4) hu (a := 4) (by norm_num)
  have c1 : Nat.choose 4 1 = 4 := by decide
  have c4 : Nat.choose 4 4 = 1 := by decide
  rw [c1] at l1; rw [c4] at l4; push_cast at l1 l4
  have l0 : 0 < len 4 α β 0 := len_pos hu (by norm_num)
  have q4 : Complex.normSq (b 4) * len 4 α β 0 = 5 / 3 * κ := by
    rw [← l4]; linarith
  have q1 : Complex.normSq (b 1) * len 4 α β 0 = 40 / 3 * κ := by
    rw [← l1]; linarith
  have hb4 : b 4 ≠ 0 := by
    intro e; rw [e] at q4; simp at q4; linarith
  have hb1 : b 1 ≠ 0 := by
    intro e; rw [e] at q1; simp at q1; linarith
  have h81 : Complex.normSq (b 1) = 8 * Complex.normSq (b 4) := by
    have : (Complex.normSq (b 1) - 8 * Complex.normSq (b 4)) * len 4 α β 0 = 0 := by linarith
    linarith [(mul_eq_zero.mp this).resolve_right l0.ne']
  set s : ℂ := 2 * ((√2 : ℝ) : ℂ) with hs
  have hs2 : Complex.normSq s = 8 := by
    rw [hs, map_mul, Complex.normSq_ofReal, Real.mul_self_sqrt (by norm_num)]
    norm_num [Complex.normSq_ofNat]
  obtain ⟨ζ, hζ6, hζ⟩ := exists_phase (w := s * b 4 / b 1)
    (normSq_unit_of_eq hb1 (by rw [map_mul, hs2, h81])) (n := 6) (by norm_num)
  have hζ6' : ζ ^ 6 * b 1 = s * b 4 := by rw [hζ6]; field_simp
  refine isRotated_of_phase (ζ := ζ) (c := b 4 * conj ζ ^ 4) hu hζ ?_ hψ fun a => ?_
  · refine mul_ne_zero hb4 (pow_ne_zero _ fun e => ?_)
    rw [e, mul_zero] at hζ; exact zero_ne_one hζ
  · fin_cases a
    · simp [f4, b0]
    · have e : b 1 = b 4 * conj ζ ^ 4 * s * (ζ * conj ζ ^ 3) := by
        have h1 : (ζ * conj ζ) ^ 6 = 1 := by rw [hζ, one_pow]
        linear_combination (-(b 1)) * h1 + conj ζ ^ 6 * hζ6' - b 4 * conj ζ ^ 6 * s * hζ
      simpa [f4, hs] using e
    · simp [f4, b2]
    · simp [f4, b3]
    · have e : b 4 = b 4 * conj ζ ^ 4 * ζ ^ 4 := by
        have h1 : (ζ * conj ζ) ^ 4 = 1 := by rw [hζ, one_pow]
        linear_combination (-(b 4)) * h1
      simpa [f4] using e

/-- **Order three**: regular octahedron. -/
theorem unique_three {ψ : Fin (6 + 1) → ℂ} (h : Anticoherent 6 3 ψ) : IsRotated 6 f6 ψ := by
  obtain ⟨α, β, hu, b, κ, hκ, b0, hψ, hE⟩ := h.expansion (by norm_num)
  have hk := kill_support hu b0 hE ((X - C 1) * (X - C 5) ^ 2) (by compute_degree)
    (by simp [Fin.sum_univ_succ]; norm_num)
    (fun a h1 _ => by
      have : (1 : ℝ) ≤ a := by exact_mod_cast h1
      simp only [eval_mul, eval_sub, eval_X, eval_C, eval_pow]
      exact mul_nonneg (by linarith) (sq_nonneg _))
  have b2 : b 2 = 0 := hk 2 (by norm_num) (by norm_num) (by norm_num)
  have b3 : b 3 = 0 := hk 3 (by norm_num) (by norm_num) (by norm_num)
  have b4 : b 4 = 0 := hk 4 (by norm_num) (by norm_num) (by norm_num)
  have b6 : b 6 = 0 := hk 6 (by norm_num) (by norm_num) (by norm_num)
  have m0 := hE (C 1) (by rw [natDegree_C]; norm_num)
  have m1 := hE X (natDegree_X_le.trans (by norm_num))
  simp [Fin.sum_univ_succ, b0, b2, b3, b4, b6] at m0 m1
  norm_num at m0 m1
  have l1 := len_formula (N := 6) hu (a := 1) (by norm_num)
  have l5 := len_formula (N := 6) hu (a := 5) (by norm_num)
  have c1 : Nat.choose 6 1 = 6 := by decide
  have c5 : Nat.choose 6 5 = 6 := by decide
  rw [c1] at l1; rw [c5] at l5; push_cast at l1 l5
  have l0 : 0 < len 6 α β 0 := len_pos hu (by norm_num)
  have q5 : Complex.normSq (b 5) * len 6 α β 0 = 21 * κ := by rw [← l5]; linarith
  have q1 : Complex.normSq (b 1) * len 6 α β 0 = 21 * κ := by rw [← l1]; linarith
  have hb5 : b 5 ≠ 0 := by intro e; rw [e] at q5; simp at q5; linarith
  have hb1 : b 1 ≠ 0 := by intro e; rw [e] at q1; simp at q1; linarith
  have h51 : Complex.normSq (-b 5) = Complex.normSq (b 1) := by
    rw [Complex.normSq_neg]
    have : (Complex.normSq (b 5) - Complex.normSq (b 1)) * len 6 α β 0 = 0 := by linarith
    linarith [(mul_eq_zero.mp this).resolve_right l0.ne']
  obtain ⟨ζ, hζ8, hζ⟩ := exists_phase (w := -b 5 / b 1) (normSq_unit_of_eq hb1 h51) (n := 8)
    (by norm_num)
  have hζ8' : ζ ^ 8 * b 1 = -b 5 := by rw [hζ8]; field_simp
  refine isRotated_of_phase (ζ := ζ) (c := b 1 * ζ ^ 4) hu hζ ?_ hψ fun a => ?_
  · refine mul_ne_zero hb1 (pow_ne_zero _ fun e => ?_)
    rw [e, zero_mul] at hζ; exact zero_ne_one hζ
  · fin_cases a
    · simp [f6, b0]
    · have e : b 1 = b 1 * ζ ^ 4 * (ζ * conj ζ ^ 5) := by
        have h1 : (ζ * conj ζ) ^ 5 = 1 := by rw [hζ, one_pow]
        linear_combination (-(b 1)) * h1
      simpa [f6] using e
    · simp [f6, b2]
    · simp [f6, b3]
    · simp [f6, b4]
    · have e : b 5 = -(b 1 * ζ ^ 4 * (ζ ^ 5 * conj ζ)) := by
        linear_combination hζ8' + b 1 * ζ ^ 8 * hζ
      simpa [f6] using e
    · simp [f6, b6]

/-- Raising the top column gives zero. -/
lemma up_col_last (N : ℕ) (α β : ℂ) :
    Lad N (α ^ 2) (-β ^ 2) (-2 * α * β) *ᵥ col N α β N = 0 := by
  have h1 := Lad_mulVec (N := N) (α ^ 2) (-β ^ 2) (-2 * α * β) (frm_vanish α β le_rfl)
  unfold col
  rw [h1]
  funext i
  rw [Pi.zero_apply, Nat.sub_self]
  refine mul_eq_zero_of_right _ ?_
  have ode : (C α * X + C β) * (C (α * N) * frm α β N 0
      - (C α * X + C β) * derivative (frm α β N 0)) = 0 := by
    have h2 := mul_derivative_pow (C α * X + C β) N
    have h3 : derivative (C α * X + C β) = C α := by simp
    rw [h3] at h2
    simp only [frm, pow_zero, mul_one, map_mul, map_natCast] at h2 ⊢
    linear_combination (-(C α * X + C β)) * h2
  set f := frm α β N 0
  have e : (C α * X + C β) * (C (α * N) * f - (C α * X + C β) * derivative f)
      = C (α ^ 2 * N) * (X * f) + C (α * β * N) * f - C (α ^ 2) * (X * (X * derivative f))
        - C (2 * α * β) * (X * derivative f) - C (β ^ 2) * derivative f := by
    simp only [map_mul, map_pow, map_ofNat]; ring
  rw [e] at ode
  have hc := congrArg (fun q : ℂ[X] => q.coeff (i : ℕ)) ode
  simp only [coeff_add, coeff_sub, coeff_C_mul, coeff_zero] at hc
  generalize (i : ℕ) = k at hc ⊢
  cases k with
  | zero =>
    simp only [coeff_X_mul_zero, coeff_derivative] at hc
    simp only [stp]
    push_cast at hc ⊢
    linear_combination hc
  | succ k =>
    simp only [coeff_X_mul, coeff_X_mul_derivative, coeff_derivative] at hc
    simp only [stp]
    push_cast at hc ⊢
    linear_combination hc

end AC
