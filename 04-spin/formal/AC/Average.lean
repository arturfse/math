module

public import AC.Spin
public import AC.OneDim

@[expose] public section

/-!
# The common moments are those of the uniform distribution

Expanding `⟨(J_z + s J_x)^k⟩` and `⟨(J_z + s J_y)^k⟩` to second order in `s` shows that the
distribution `|ψ_a|²` is annihilated by the difference operator `T 1 N`.
-/

namespace AC
open Matrix Polynomial ComplexConjugate

section second_order

variable {n : ℕ}

/-- First order coefficients. -/
def uu : ℕ → ℂ → ℂ → ℂ
  | 0, _, _ => 0
  | k + 1, y, z => y * uu k y z + z ^ k

/-- Second order coefficients. -/
def vv : ℕ → ℂ → ℂ → ℂ → ℂ
  | 0, _, _, _ => 0
  | k + 1, w, y, z => w * vv k w y z + uu k y z

lemma uu_closed (k : ℕ) (y z : ℂ) : (y - z) * uu k y z = y ^ k - z ^ k := by
  induction k with
  | zero => simp [uu]
  | succ k ih => rw [uu]; linear_combination y * ih

lemma vv_closed (k : ℕ) (y z : ℂ) :
    (y - z) ^ 2 * vv (k + 1) z y z = y ^ (k + 1) - z ^ (k + 1) - (k + 1) * z ^ k * (y - z) := by
  induction k with
  | zero => simp [uu, vv]
  | succ k ih =>
    rw [vv]
    have h := uu_closed (k + 1) y z
    push_cast
    linear_combination z * ih + (y - z) * h

/-- The matrix `diag z + X B` over `ℂ[X]`. -/
noncomputable def pen (z : Fin n → ℂ) (B : Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Fin n) (Fin n) ℂ[X] :=
  Matrix.of fun i j => C (diagonal z i j) + X * C (B i j)

lemma pen_mul (z : Fin n → ℂ) (B : Matrix (Fin n) (Fin n) ℂ) (M : Matrix (Fin n) (Fin n) ℂ[X])
    (i j : Fin n) : (pen z B * M) i j = C (z i) * M i j + ∑ l, X * (C (B i l) * M l j) := by
  simp only [Matrix.mul_apply, pen, Matrix.of_apply, add_mul, Finset.sum_add_distrib]
  congr 1
  · rw [Finset.sum_eq_single i]
    · rw [diagonal_apply_eq]
    · intro b _ hb; rw [diagonal_apply_ne _ hb.symm]; simp
    · simp
  · exact Finset.sum_congr rfl fun l _ => by ring

lemma pen_coeff (z : Fin n → ℂ) (B : Matrix (Fin n) (Fin n) ℂ) (k : ℕ) :
    ∀ i j, ((pen z B ^ k) i j).coeff 0 = (if i = j then z i ^ k else 0) ∧
      ((pen z B ^ k) i j).coeff 1 = B i j * uu k (z i) (z j) ∧
      ((pen z B ^ k) i j).coeff 2 = ∑ l, B i l * B l j * vv k (z i) (z l) (z j) := by
  induction k with
  | zero =>
    intro i j
    rw [pow_zero, Matrix.one_apply]
    split_ifs with h
    · simp [uu, vv, coeff_one]
    · simp [uu, vv]
  | succ k ih =>
    intro i j
    rw [pow_succ', pen_mul]
    obtain ⟨h0, h1, h2⟩ := ih i j
    refine ⟨?_, ?_, ?_⟩
    · rw [coeff_add, coeff_C_mul, h0, finsetSum_coeff, Finset.sum_eq_zero fun l _ => by simp]
      split_ifs with h
      · rw [pow_succ']; ring
      · ring
    · rw [coeff_add, coeff_C_mul, h1, finsetSum_coeff]
      have : ∑ l, (X * (C (B i l) * (pen z B ^ k) l j)).coeff 1 = B i j * z j ^ k := by
        rw [Finset.sum_eq_single j]
        · rw [coeff_X_mul, coeff_C_mul, (ih j j).1]; simp
        · intro b _ hb
          rw [coeff_X_mul, coeff_C_mul, (ih b j).1, ite_eq_right hb, mul_zero]
        · simp
      rw [this, uu]; ring
    · rw [coeff_add, coeff_C_mul, h2, finsetSum_coeff, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [coeff_X_mul, coeff_C_mul, (ih l j).2.1, vv]; ring

lemma pen_eval (z : Fin n → ℂ) (B : Matrix (Fin n) (Fin n) ℂ) (s : ℂ) (k : ℕ) (i j : Fin n) :
    ((pen z B ^ k) i j).eval s = ((diagonal z + s • B) ^ k) i j := by
  have h : (evalRingHom s).mapMatrix (pen z B) = diagonal z + s • B := by
    ext i j
    simp only [pen, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, coe_evalRingHom,
      eval_add, eval_mul, eval_C, eval_X, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  have h2 : (evalRingHom s).mapMatrix (pen z B ^ k) = (diagonal z + s • B) ^ k := by
    rw [map_pow, h]
  rw [← h2]; simp

/-- `⟨ψ| (diag z + X B)^k |ψ⟩` as a polynomial. -/
noncomputable def Fpoly (z : Fin n → ℂ) (B : Matrix (Fin n) (Fin n) ℂ) (ψ : Fin n → ℂ) (k : ℕ) :
    ℂ[X] := ∑ i, ∑ j, C (conj (ψ i) * ψ j) * (pen z B ^ k) i j

lemma Fpoly_eval (z : Fin n → ℂ) (B : Matrix (Fin n) (Fin n) ℂ) (ψ : Fin n → ℂ) (k : ℕ) (s : ℂ) :
    (Fpoly z B ψ k).eval s = star ψ ⬝ᵥ ((diagonal z + s • B) ^ k *ᵥ ψ) := by
  simp only [Fpoly, eval_finsetSum, eval_mul, eval_C, pen_eval, dotProduct, mulVec, Pi.star_apply,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [Complex.star_def]; ring

lemma Fpoly_coeff_two (z : Fin n → ℂ) (B : Matrix (Fin n) (Fin n) ℂ) (ψ : Fin n → ℂ) (k : ℕ) :
    (Fpoly z B ψ k).coeff 2
      = ∑ i, ∑ j, conj (ψ i) * ψ j * ∑ l, B i l * B l j * vv k (z i) (z l) (z j) := by
  simp only [Fpoly, finsetSum_coeff, coeff_C_mul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [(pen_coeff z B k i j).2.2]

end second_order

lemma coeff_two_one_add_sq (r : ℕ) : (((1 : ℂ[X]) + X ^ 2) ^ r).coeff 2 = (r : ℂ) := by
  have h : ((1 : ℂ[X]) + X ^ 2) ^ r = expand ℂ 2 ((1 + X) ^ r) := by simp
  rw [h, show (2 : ℕ) = 1 * 2 from rfl, coeff_expand_mul (by norm_num), coeff_one_add_X_pow]
  simp

variable {N t : ℕ} {ψ : Fin (N + 1) → ℂ}

/-- Second order coefficient along a direction `B` for which `(J_z + s B)/√(1+s²)` is again a
component of the spin. -/
lemma second_coeff (B : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) {k : ℕ} {c : ℂ}
    (hplus : star ψ ⬝ᵥ (Jz N ^ k *ᵥ ψ) = c) (hminus : star ψ ⬝ᵥ ((-Jz N) ^ k *ᵥ ψ) = c)
    (hB : ∀ s : ℝ, star ψ ⬝ᵥ (((((√(1 + s ^ 2))⁻¹ : ℝ) : ℂ) • (Jz N + (s : ℂ) • B)) ^ k *ᵥ ψ) = c) :
    (Fpoly (fun a : Fin (N + 1) => ((a : ℕ) : ℂ) - (N : ℂ) / 2) B ψ k).coeff 2 = c * k / 2 := by
  set F := Fpoly (fun a : Fin (N + 1) => ((a : ℕ) : ℂ) - (N : ℂ) / 2) B ψ k with hF
  have hev : ∀ s : ℝ, F.eval (s : ℂ) = ((√(1 + s ^ 2) : ℝ) : ℂ) ^ k * c := by
    intro s
    have hpos : 0 < 1 + s ^ 2 := by positivity
    have hne : ((√(1 + s ^ 2) : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.mpr hpos).ne'
    rw [hF, Fpoly_eval, ← hB s, smul_pow, smul_mulVec, dotProduct_smul, smul_eq_mul, ← mul_assoc,
      ← mul_pow]
    have : ((√(1 + s ^ 2) : ℝ) : ℂ) * (((√(1 + s ^ 2))⁻¹ : ℝ) : ℂ) = 1 := by
      push_cast; exact mul_inv_cancel₀ hne
    rw [this, one_pow, one_mul]; rfl
  have hinf : ∀ G : ℂ[X], (∀ s : ℝ, F.eval (s : ℂ) = G.eval (s : ℂ)) → F = G := by
    intro G hG
    refine eq_of_infinite_eval_eq F G (Set.Infinite.mono ?_
      (Set.infinite_range_of_injective Complex.ofReal_injective))
    rintro _ ⟨s, rfl⟩; exact hG s
  rcases Nat.even_or_odd' k with ⟨r, rfl | rfl⟩
  · have : F = C c * (1 + X ^ 2) ^ r := by
      refine hinf _ fun s => ?_
      have h2 : ((√(1 + s ^ 2) : ℝ) : ℂ) ^ 2 = 1 + (s : ℂ) ^ 2 := by
        have : (√(1 + s ^ 2)) ^ 2 = 1 + s ^ 2 := Real.sq_sqrt (by positivity)
        exact_mod_cast this
      rw [hev, pow_mul, h2]; simp; ring
    rw [this, coeff_C_mul, coeff_two_one_add_sq]; push_cast; ring
  · have hc : c = 0 := by
      have h1 : star ψ ⬝ᵥ ((-Jz N) ^ (2 * r + 1) *ᵥ ψ) = -c := by
        rw [← hplus, Odd.neg_pow ⟨r, rfl⟩, neg_mulVec, dotProduct_neg]
      rw [h1] at hminus
      have : (2 : ℂ) * c = 0 := by linear_combination -hminus
      exact (mul_eq_zero.mp this).resolve_left two_ne_zero
    have : F = 0 := by
      refine hinf _ fun s => ?_
      rw [hev, hc]; simp
    rw [this, hc]; simp

lemma Jz_eq : Jz N = diagonal fun a : Fin (N + 1) => ((a : ℕ) : ℂ) - (N : ℂ) / 2 := rfl

/-- The products that occur in the sum over `J_x` and `J_y`. -/
lemma JJ_apply (i j l : Fin (N + 1)) :
    Jx N i l * Jx N l j + Jy N i l * Jy N l j
      = if i = j then (1 / 2 : ℂ) * ((if (i : ℕ) = l + 1 then ((i : ℕ) : ℂ) * ((N : ℂ) - l) else 0)
          + (if (l : ℕ) = i + 1 then ((l : ℕ) : ℂ) * ((N : ℂ) - i) else 0)) else 0 := by
  have hsq : ∀ a b : Fin (N + 1), (a : ℕ) = b + 1 →
      ((√((a : ℕ) * ((N : ℝ) - b)) : ℝ) : ℂ) * ((√((a : ℕ) * ((N : ℝ) - b)) : ℝ) : ℂ)
        = ((a : ℕ) : ℂ) * ((N : ℂ) - b) := by
    intro a b _
    have hb : ((b : ℕ) : ℝ) ≤ N := by exact_mod_cast (by omega : (b : ℕ) ≤ N)
    have h0 : (0 : ℝ) ≤ (a : ℕ) * ((N : ℝ) - b) := mul_nonneg (Nat.cast_nonneg _) (by linarith)
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt h0]; push_cast; ring
  have e : Jx N i l * Jx N l j + Jy N i l * Jy N l j
      = (1 / 2 : ℂ) * (Jp N i l * conj (Jp N j l) + conj (Jp N l i) * Jp N l j) := by
    simp only [Jx, Jy, Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, smul_eq_mul,
      Matrix.conjTranspose_apply, Complex.star_def]
    linear_combination ((1 / 4 : ℂ)) * (Jp N i l - conj (Jp N l i)) * (Jp N l j - conj (Jp N j l))
      * (Complex.I_sq)
  rw [e]
  simp only [Jp, Matrix.of_apply]
  rcases eq_or_ne i j with rfl | hij
  · rw [ite_eq_left rfl]
    congr 1
    congr 1
    · split_ifs with h
      · rw [Complex.conj_ofReal, hsq i l h]
      · simp
    · split_ifs with h
      · rw [Complex.conj_ofReal, hsq l i h]
      · simp
  · rw [ite_eq_right hij]
    have hij' : (i : ℕ) ≠ j := fun h => hij (Fin.ext h)
    have h1 : ¬ ((i : ℕ) = l + 1 ∧ (j : ℕ) = l + 1) := fun h => hij' (by omega)
    have h2 : ¬ ((l : ℕ) = i + 1 ∧ (l : ℕ) = j + 1) := fun h => hij' (by omega)
    have t1 : (if (i : ℕ) = l + 1 then ((√((i : ℕ) * ((N : ℝ) - l)) : ℝ) : ℂ) else 0)
        * conj (if (j : ℕ) = l + 1 then ((√((j : ℕ) * ((N : ℝ) - l)) : ℝ) : ℂ) else 0) = 0 := by
      by_cases a : (i : ℕ) = l + 1
      · rw [ite_eq_right (fun b : (j : ℕ) = l + 1 => h1 ⟨a, b⟩), map_zero, mul_zero]
      · rw [ite_eq_right a, zero_mul]
    have t2 : conj (if (l : ℕ) = i + 1 then ((√((l : ℕ) * ((N : ℝ) - i)) : ℝ) : ℂ) else 0)
        * (if (l : ℕ) = j + 1 then ((√((l : ℕ) * ((N : ℝ) - j)) : ℝ) : ℂ) else 0) = 0 := by
      by_cases a : (l : ℕ) = i + 1
      · rw [ite_eq_right (fun b : (l : ℕ) = j + 1 => h2 ⟨a, b⟩), mul_zero]
      · rw [ite_eq_right a, map_zero, zero_mul]
    rw [t1, t2]; ring

/-- The first consequence of anticoherence: `|ψ_a|²` is annihilated by `T 1 N`. -/
lemma Anticoherent.T_sum (h : Anticoherent N t ψ) {k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ t) :
    ∑ a : Fin (N + 1), Complex.normSq (ψ a) * T 1 N (fun x => (x - (N : ℝ) / 2) ^ k) (a : ℕ)
      = 0 := by
  obtain ⟨c, hc⟩ := h.2 k hk1 hk
  have hz : ∀ s : ℝ, nJ N 0 0 s = (s : ℂ) • Jz N := by
    intro s; simp [nJ]
  have hplus : star ψ ⬝ᵥ (Jz N ^ k *ᵥ ψ) = c := by
    have := hc 0 0 1 (by norm_num); rw [hz] at this; simpa using this
  have hminus : star ψ ⬝ᵥ ((-Jz N) ^ k *ᵥ ψ) = c := by
    have := hc 0 0 (-1) (by norm_num); rw [hz] at this; simpa using this
  have hunit : ∀ s : ℝ, ((√(1 + s ^ 2))⁻¹) ^ 2 * (1 + s ^ 2) = 1 := by
    intro s
    have hpos : 0 < 1 + s ^ 2 := by positivity
    rw [inv_pow, Real.sq_sqrt hpos.le]; exact inv_mul_cancel₀ hpos.ne'
  have hx := second_coeff (ψ := ψ) (Jx N) hplus hminus (fun s => by
    have := hc ((√(1 + s ^ 2))⁻¹ * s) 0 ((√(1 + s ^ 2))⁻¹) (by linear_combination hunit s)
    rw [← this]; congr 3
    simp only [nJ]; push_cast; simp only [zero_smul, add_zero, smul_add, smul_smul, mul_comm]
    abel)
  have hy := second_coeff (ψ := ψ) (Jy N) hplus hminus (fun s => by
    have := hc 0 ((√(1 + s ^ 2))⁻¹ * s) ((√(1 + s ^ 2))⁻¹) (by linear_combination hunit s)
    rw [← this]; congr 3
    simp only [nJ]; push_cast; simp only [zero_smul, zero_add, smul_add, smul_smul, mul_comm]
    abel)
  have hc0 : c = ∑ a : Fin (N + 1),
      (Complex.normSq (ψ a) : ℂ) * (((a : ℕ) : ℂ) - (N : ℂ) / 2) ^ k := by
    rw [← hplus, Jz_eq, diagonal_pow]
    simp only [dotProduct, mulVec_diagonal, Pi.star_apply, Pi.pow_apply]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Complex.normSq_eq_conj_mul_self, Complex.star_def]; ring
  obtain ⟨k, rfl⟩ : ∃ r, k = r + 1 := ⟨k - 1, by omega⟩
  set z : Fin (N + 1) → ℂ := fun a => ((a : ℕ) : ℂ) - (N : ℂ) / 2 with hzdef
  have hsum := congrArg₂ (· + ·) hx hy
  simp only [Fpoly_coeff_two] at hsum
  rw [← Finset.sum_add_distrib] at hsum
  have inner : ∀ i : Fin (N + 1),
      (∑ j, conj (ψ i) * ψ j * ∑ l, Jx N i l * Jx N l j * vv (k + 1) (z i) (z l) (z j))
        + (∑ j, conj (ψ i) * ψ j * ∑ l, Jy N i l * Jy N l j * vv (k + 1) (z i) (z l) (z j))
      = (Complex.normSq (ψ i) : ℂ) * (-(1 / 2) *
          ((T 1 N (fun x => (x - (N : ℝ) / 2) ^ (k + 1)) (i : ℕ) : ℝ) : ℂ)
          + (k + 1) * z i ^ (k + 1)) := by
    intro i
    rw [← Finset.sum_add_distrib]
    have step : ∀ j, conj (ψ i) * ψ j * (∑ l, Jx N i l * Jx N l j * vv (k + 1) (z i) (z l) (z j))
        + conj (ψ i) * ψ j * (∑ l, Jy N i l * Jy N l j * vv (k + 1) (z i) (z l) (z j))
        = conj (ψ i) * ψ j * ∑ l, (Jx N i l * Jx N l j + Jy N i l * Jy N l j)
            * vv (k + 1) (z i) (z l) (z j) := by
      intro j
      rw [← mul_add, ← Finset.sum_add_distrib]
      congr 1; exact Finset.sum_congr rfl fun l _ => by ring
    simp only [step]
    rw [Finset.sum_eq_single i]
    · rw [← Complex.normSq_eq_conj_mul_self]
      congr 1
      simp only [JJ_apply, ite_true]
      -- the two neighbours of `i`
      have hdown : ∑ l : Fin (N + 1), (if (i : ℕ) = l + 1 then ((i : ℕ) : ℂ) * ((N : ℂ) - l) else 0)
          * vv (k + 1) (z i) (z l) (z i)
          = ((i : ℕ) : ℂ) * ((N : ℂ) + 1 - i)
            * ((z i - 1) ^ (k + 1) - z i ^ (k + 1) + (k + 1) * z i ^ k) := by
        rcases Nat.eq_zero_or_pos (i : ℕ) with h0 | h0
        · rw [Finset.sum_eq_zero fun l _ => by rw [ite_eq_right (by omega), zero_mul], h0]; simp
        · rw [Finset.sum_eq_single (⟨i - 1, by omega⟩ : Fin (N + 1))]
          · rw [ite_eq_left (by simp only; omega)]
            have e : z ⟨i - 1, by omega⟩ = z i - 1 := by
              simp only [hzdef]; rw [Nat.cast_sub h0]; push_cast; ring
            have e' : (((i : ℕ) - 1 : ℕ) : ℂ) = (i : ℕ) - 1 := by rw [Nat.cast_sub h0]; simp
            have := vv_closed k (z i - 1) (z i)
            rw [e, e']
            linear_combination (((i : ℕ) : ℂ) * ((N : ℂ) + 1 - i)) * this
          · intro b _ hb
            rw [ite_eq_right, zero_mul]
            intro h; exact hb (Fin.ext (by simp only; omega))
          · simp
      have hup : ∑ l : Fin (N + 1), (if (l : ℕ) = i + 1 then ((l : ℕ) : ℂ) * ((N : ℂ) - i) else 0)
          * vv (k + 1) (z i) (z l) (z i)
          = (((i : ℕ) : ℂ) + 1) * ((N : ℂ) - i)
            * ((z i + 1) ^ (k + 1) - z i ^ (k + 1) - (k + 1) * z i ^ k) := by
        rcases Nat.lt_or_ge (i : ℕ) N with h0 | h0
        · rw [Finset.sum_eq_single (⟨i + 1, by omega⟩ : Fin (N + 1))]
          · rw [ite_eq_left rfl]
            have e : z ⟨i + 1, by omega⟩ = z i + 1 := by simp only [hzdef]; push_cast; ring
            have := vv_closed k (z i + 1) (z i)
            rw [e]; push_cast
            linear_combination ((((i : ℕ) : ℂ) + 1) * ((N : ℂ) - i)) * this
          · intro b _ hb
            rw [ite_eq_right, zero_mul]
            intro h; exact hb (Fin.ext (by simpa using h))
          · simp
        · have hi : (i : ℕ) = N := by omega
          rw [Finset.sum_eq_zero fun l _ => by rw [ite_eq_right (by omega), zero_mul], hi]; simp
      have split : ∑ l : Fin (N + 1), (1 / 2 : ℂ) * ((if (i : ℕ) = l + 1 then
            ((i : ℕ) : ℂ) * ((N : ℂ) - l) else 0)
            + (if (l : ℕ) = i + 1 then ((l : ℕ) : ℂ) * ((N : ℂ) - i) else 0))
            * vv (k + 1) (z i) (z l) (z i)
          = (1 / 2 : ℂ) * ((∑ l : Fin (N + 1), (if (i : ℕ) = l + 1 then
              ((i : ℕ) : ℂ) * ((N : ℂ) - l) else 0) * vv (k + 1) (z i) (z l) (z i))
            + ∑ l : Fin (N + 1), (if (l : ℕ) = i + 1 then ((l : ℕ) : ℂ) * ((N : ℂ) - i) else 0)
              * vv (k + 1) (z i) (z l) (z i)) := by
        rw [← Finset.sum_add_distrib, Finset.mul_sum]
        exact Finset.sum_congr rfl fun l _ => by ring
      rw [split, hdown, hup]
      simp only [T, hzdef]; push_cast; ring
    · intro j _ hj
      rw [Finset.sum_eq_zero fun l _ => by rw [JJ_apply, ite_eq_right hj.symm, zero_mul], mul_zero]
    · simp
  simp only [inner] at hsum
  have final : ((∑ a : Fin (N + 1), Complex.normSq (ψ a)
      * T 1 N (fun x => (x - (N : ℝ) / 2) ^ (k + 1)) (a : ℕ) : ℝ) : ℂ) = 0 := by
    have e1 : ∑ i : Fin (N + 1), (Complex.normSq (ψ i) : ℂ) * (-(1 / 2) *
          ((T 1 N (fun x => (x - (N : ℝ) / 2) ^ (k + 1)) (i : ℕ) : ℝ) : ℂ)
          + (k + 1) * z i ^ (k + 1))
        = -(1 / 2) * ((∑ a : Fin (N + 1), Complex.normSq (ψ a)
            * T 1 N (fun x => (x - (N : ℝ) / 2) ^ (k + 1)) (a : ℕ) : ℝ) : ℂ) + (k + 1) * c := by
      rw [hc0]; push_cast
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [e1] at hsum
    push_cast at hsum ⊢
    linear_combination (-2 : ℂ) * hsum
  exact_mod_cast final

end AC
