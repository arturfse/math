module

public import AC.Necessary

@[expose] public section

/-!
# Ladder operators in the rotated frame, and the expansion of a state in that frame
-/

namespace AC
open Matrix Polynomial ComplexConjugate

variable {N t : ℕ} {ψ : Fin (N + 1) → ℂ}

/-- First order equation for the raising operator `u ∂_w`. -/
lemma frm_up_ode {α β : ℂ} (h : α * conj α + β * conj β = 1) (a b : ℕ) :
    (C α * X + C β) * (C (α * (a + b + 1)) * frm α β a (b + 1)
      - (C α * X + C β) * derivative (frm α β a (b + 1)))
      = C ((b : ℂ) + 1) * frm α β (a + 1) b := by
  set u : ℂ[X] := C α * X + C β with hu
  set w : ℂ[X] := C (conj α) - C (conj β) * X with hw
  have du : derivative u = C α := by simp [hu]
  have dw : derivative w = - C (conj β) := by simp [hw]
  have h1 := mul_derivative_pow u a
  have h2 : derivative (w ^ (b + 1)) = C ((b : ℂ) + 1) * w ^ b * derivative w := by
    rw [derivative_pow_succ]
  rw [du] at h1; rw [dw] at h2
  have huw : C α * w + C (conj β) * u = 1 := by
    rw [hu, hw]
    have : (1 : ℂ[X]) = C (α * conj α + β * conj β) := by rw [h]; simp
    rw [this]; simp only [map_add, map_mul]; ring
  have e : derivative (frm α β a (b + 1))
      = derivative (u ^ a) * w ^ (b + 1) + u ^ a * derivative (w ^ (b + 1)) := by
    rw [frm, derivative_mul]
  rw [e, h2, show frm α β a (b + 1) = u ^ a * w ^ (b + 1) from rfl,
    show frm α β (a + 1) b = u ^ (a + 1) * w ^ b from rfl]
  simp only [map_mul, map_add, map_natCast, map_one] at h1 ⊢
  linear_combination (-(u * w ^ (b + 1))) * h1 + (((b : ℂ[X]) + 1) * u ^ (a + 1) * w ^ b) * huw

/-- First order equation for the lowering operator `w ∂_u`. -/
lemma frm_down_ode {α β : ℂ} (h : α * conj α + β * conj β = 1) (a b : ℕ) :
    (C (conj α) - C (conj β) * X) * (C (conj β * (a + 1 + b)) * frm α β (a + 1) b
      + (C (conj α) - C (conj β) * X) * derivative (frm α β (a + 1) b))
      = C ((a : ℂ) + 1) * frm α β a (b + 1) := by
  set u : ℂ[X] := C α * X + C β with hu
  set w : ℂ[X] := C (conj α) - C (conj β) * X with hw
  have du : derivative u = C α := by simp [hu]
  have dw : derivative w = - C (conj β) := by simp [hw]
  have h1 := mul_derivative_pow w b
  have h2 : derivative (u ^ (a + 1)) = C ((a : ℂ) + 1) * u ^ a * derivative u := by
    rw [derivative_pow_succ]
  rw [dw] at h1; rw [du] at h2
  have huw : C α * w + C (conj β) * u = 1 := by
    rw [hu, hw]
    have : (1 : ℂ[X]) = C (α * conj α + β * conj β) := by rw [h]; simp
    rw [this]; simp only [map_add, map_mul]; ring
  have e : derivative (frm α β (a + 1) b)
      = derivative (u ^ (a + 1)) * w ^ b + u ^ (a + 1) * derivative (w ^ b) := by
    rw [frm, derivative_mul]
  rw [e, h2, show frm α β (a + 1) b = u ^ (a + 1) * w ^ b from rfl,
    show frm α β a (b + 1) = u ^ a * w ^ (b + 1) from rfl]
  simp only [map_mul, map_add, map_natCast, map_one] at h1 ⊢
  linear_combination (w * u ^ (a + 1)) * h1 + (((a : ℂ[X]) + 1) * u ^ a * w ^ (b + 1)) * huw

lemma stp_up {α β : ℂ} (h : α * conj α + β * conj β = 1) {a b : ℕ} (hab : a + b + 1 = N) (i : ℕ) :
    stp N (α ^ 2) (-β ^ 2) (-2 * α * β) (frm α β a (b + 1)).coeff i
      = ((b : ℂ) + 1) * (frm α β (a + 1) b).coeff i := by
  have hN : (a : ℂ) + b + 1 = N := by exact_mod_cast hab
  have ode := frm_up_ode h a b
  set f := frm α β a (b + 1) with hf
  rw [hN] at ode
  have e : (C α * X + C β) * (C (α * N) * f - (C α * X + C β) * derivative f)
      = C (α ^ 2 * N) * (X * f) + C (α * β * N) * f - C (α ^ 2) * (X * (X * derivative f))
        - C (2 * α * β) * (X * derivative f) - C (β ^ 2) * derivative f := by
    simp only [map_mul, map_pow, map_ofNat]; ring
  rw [e] at ode
  have hc := congrArg (fun q : ℂ[X] => q.coeff i) ode
  simp only [coeff_add, coeff_sub, coeff_C_mul] at hc
  cases i with
  | zero =>
    simp only [coeff_X_mul_zero, coeff_derivative] at hc
    simp only [stp]
    push_cast at hc ⊢
    linear_combination hc
  | succ i =>
    simp only [coeff_X_mul, coeff_X_mul_derivative, coeff_derivative] at hc
    simp only [stp]
    push_cast at hc ⊢
    linear_combination hc

lemma stp_down {α β : ℂ} (h : α * conj α + β * conj β = 1) {a b : ℕ} (hab : a + 1 + b = N)
    (i : ℕ) :
    stp N (-conj β ^ 2) (conj α ^ 2) (-2 * conj α * conj β) (frm α β (a + 1) b).coeff i
      = ((a : ℂ) + 1) * (frm α β a (b + 1)).coeff i := by
  have hN : (a : ℂ) + 1 + b = N := by exact_mod_cast hab
  have ode := frm_down_ode h a b
  set f := frm α β (a + 1) b with hf
  rw [hN] at ode
  have e : (C (conj α) - C (conj β) * X) * (C (conj β * N) * f
        + (C (conj α) - C (conj β) * X) * derivative f)
      = C (conj α * conj β * N) * f - C (conj β ^ 2 * N) * (X * f) + C (conj α ^ 2) * derivative f
        - C (2 * conj α * conj β) * (X * derivative f)
        + C (conj β ^ 2) * (X * (X * derivative f)) := by
    simp only [map_mul, map_pow, map_ofNat]; ring
  rw [e] at ode
  have hc := congrArg (fun q : ℂ[X] => q.coeff i) ode
  simp only [coeff_add, coeff_sub, coeff_C_mul] at hc
  cases i with
  | zero =>
    simp only [coeff_X_mul_zero, coeff_derivative] at hc
    simp only [stp]
    push_cast at hc ⊢
    linear_combination hc
  | succ i =>
    simp only [coeff_X_mul, coeff_X_mul_derivative, coeff_derivative] at hc
    simp only [stp]
    push_cast at hc ⊢
    linear_combination hc

/-- Columns of `Wm` as vectors. -/
noncomputable def col (N : ℕ) (α β : ℂ) (a : ℕ) : Fin (N + 1) → ℂ :=
  fun i => (S N i : ℂ) * (frm α β a (N - a)).coeff i

lemma frm_vanish (α β : ℂ) {a : ℕ} (ha : a ≤ N) :
    ∀ i, N < i → (frm α β a (N - a)).coeff i = 0 := fun i hi =>
  coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (frm_natDegree_le α β a (N - a)) (by omega))

lemma up_col {α β : ℂ} (h : α * conj α + β * conj β = 1) {a : ℕ} (ha : a < N) :
    Lad N (α ^ 2) (-β ^ 2) (-2 * α * β) *ᵥ col N α β a = ((N : ℂ) - a) • col N α β (a + 1) := by
  have h1 := Lad_mulVec (N := N) (α ^ 2) (-β ^ 2) (-2 * α * β) (frm_vanish α β ha.le)
  unfold col
  rw [h1]
  funext i
  obtain ⟨b, hb⟩ : ∃ b, N - a = b + 1 := ⟨N - a - 1, by omega⟩
  have hb' : N - (a + 1) = b := by omega
  have hbN : (N : ℂ) - a = b + 1 := by
    have : (N : ℂ) = a + (b + 1) := by exact_mod_cast (by omega : N = a + (b + 1))
    rw [this]; ring
  rw [hb, stp_up h (by omega), Pi.smul_apply, smul_eq_mul, hb', hbN]; ring

lemma down_col {α β : ℂ} (h : α * conj α + β * conj β = 1) {a : ℕ} (ha : a < N) :
    Lad N (-conj β ^ 2) (conj α ^ 2) (-2 * conj α * conj β) *ᵥ col N α β (a + 1)
      = ((a : ℂ) + 1) • col N α β a := by
  have h1 := Lad_mulVec (N := N) (-conj β ^ 2) (conj α ^ 2) (-2 * conj α * conj β)
    (frm_vanish α β (by omega : a + 1 ≤ N))
  unfold col
  rw [h1]
  funext i
  have hb : N - a = N - (a + 1) + 1 := by omega
  rw [stp_down h (by omega), Pi.smul_apply, smul_eq_mul, hb]; ring

lemma Lad_up_adj (α β : ℂ) : (Lad N (α ^ 2) (-β ^ 2) (-2 * α * β))ᴴ
    = Lad N (-conj β ^ 2) (conj α ^ 2) (-2 * conj α * conj β) := by
  have h : (Jz N)ᴴ = Jz N := by
    unfold Jz; rw [diagonal_conjTranspose]; congr 1; funext a; simp
  have h2 : conj (2 : ℂ) = 2 := by exact_mod_cast Complex.conj_ofReal 2
  unfold Lad
  simp only [conjTranspose_add, conjTranspose_smul, conjTranspose_conjTranspose, h,
    Complex.star_def, map_mul, map_neg, map_pow, h2]
  abel

/-- Squared length of a column. -/
noncomputable def len (N : ℕ) (α β : ℂ) (a : ℕ) : ℝ :=
  ∑ i : Fin (N + 1), Complex.normSq (col N α β a i)

lemma len_eq (α β : ℂ) (a : ℕ) : star (col N α β a) ⬝ᵥ col N α β a = (len N α β a : ℂ) := by
  simp only [dotProduct, Pi.star_apply, len]
  push_cast
  exact Finset.sum_congr rfl fun i _ => by
    rw [Complex.normSq_eq_conj_mul_self]; rfl

lemma len_pos {α β : ℂ} (h : α * conj α + β * conj β = 1) {a : ℕ} (ha : a ≤ N) :
    0 < len N α β a := by
  obtain ⟨i, hi⟩ := Wm_ne_zero (N := N) h ⟨a, by omega⟩
  exact Finset.sum_pos' (fun i _ => Complex.normSq_nonneg _)
    ⟨i, Finset.mem_univ i, Complex.normSq_pos.mpr hi⟩

/-- Ratio of consecutive lengths. -/
lemma len_succ {α β : ℂ} (h : α * conj α + β * conj β = 1) {a : ℕ} (ha : a < N) :
    ((N : ℝ) - a) * len N α β (a + 1) = (a + 1) * len N α β a := by
  have e1 : star (col N α β (a + 1)) ⬝ᵥ (Lad N (α ^ 2) (-β ^ 2) (-2 * α * β) *ᵥ col N α β a)
      = ((N : ℂ) - a) * len N α β (a + 1) := by
    rw [up_col h ha, dotProduct_smul, len_eq, smul_eq_mul]
  have e2 : star (col N α β (a + 1)) ⬝ᵥ (Lad N (α ^ 2) (-β ^ 2) (-2 * α * β) *ᵥ col N α β a)
      = ((a : ℂ) + 1) * len N α β a := by
    rw [dotProduct_mulVec]
    have : star (col N α β (a + 1)) ᵥ* Lad N (α ^ 2) (-β ^ 2) (-2 * α * β)
        = star (((a : ℂ) + 1) • col N α β a) := by
      rw [← down_col h ha, star_mulVec, ← Lad_up_adj, conjTranspose_conjTranspose]
    rw [this, star_smul, smul_dotProduct, len_eq, smul_eq_mul]
    congr 1
    simp
  rw [e1] at e2
  apply Complex.ofReal_injective
  push_cast
  exact e2

/-- Binomial form of the lengths. -/
lemma len_formula {α β : ℂ} (h : α * conj α + β * conj β = 1) {a : ℕ} (ha : a ≤ N) :
    len N α β a * N.choose a = len N α β 0 := by
  induction a with
  | zero => simp
  | succ a ih =>
    have h1 := len_succ h (by omega : a < N)
    have h2 := ih (by omega)
    have h3 : ((N.choose (a + 1) : ℕ) : ℝ) * (a + 1) = N.choose a * ((N : ℝ) - a) := by
      have := Nat.choose_succ_right_eq N a
      have h4 : (N.choose (a + 1) : ℝ) * ((a + 1 : ℕ) : ℝ) = (N.choose a : ℝ) * ((N - a : ℕ) : ℝ) := by
        exact_mod_cast this
      rw [Nat.cast_sub (by omega)] at h4
      push_cast at h4; exact h4
    have hpos : (0 : ℝ) < a + 1 := by positivity
    have : ((a : ℝ) + 1) * (len N α β (a + 1) * N.choose (a + 1))
        = ((a : ℝ) + 1) * len N α β 0 := by
      rw [← h2]
      linear_combination len N α β (a + 1) * h3 + (N.choose a : ℝ) * h1
    exact mul_left_cancel₀ hpos.ne' this

end AC
