module

public import AC.Ladder
public import AC.Examples

@[expose] public section

/-!
# Uniqueness in the equality case
-/

namespace AC
open Matrix Polynomial ComplexConjugate

variable {N t : ℕ} {ψ : Fin (N + 1) → ℂ}

/-! ### Expansion in the rotated frame -/

lemma col_eigen {α β : ℂ} (h : α * conj α + β * conj β = 1) {a : ℕ} (ha : a ≤ N) :
    Lad N (α * conj β) (conj α * β) (α * conj α - β * conj β) *ᵥ col N α β a
      = (((a : ℝ) - (N : ℝ) / 2 : ℝ) : ℂ) • col N α β a := by
  have h1 := Lad_mulVec (N := N) (α * conj β) (conj α * β) (α * conj α - β * conj β)
    (frm_vanish α β ha)
  unfold col
  rw [h1]
  funext i
  rw [stp_frm h (by omega), Pi.smul_apply, smul_eq_mul]; push_cast; ring

lemma frame_herm (α β : ℂ) :
    (Lad N (α * conj β) (conj α * β) (α * conj α - β * conj β)).IsHermitian := by
  have hα : α * conj α = (Complex.normSq α : ℂ) := by
    rw [Complex.normSq_eq_conj_mul_self, mul_comm]
  have hβ : β * conj β = (Complex.normSq β : ℂ) := by
    rw [Complex.normSq_eq_conj_mul_self, mul_comm]
  have := Lad_isHermitian (N := N) (α * conj β) (Complex.normSq α - Complex.normSq β)
  rw [hα, hβ]
  have e : conj (α * conj β) = conj α * β := by simp
  rw [e] at this; push_cast at this; exact this

lemma col_orth {α β : ℂ} (h : α * conj α + β * conj β = 1) {a b : ℕ} (ha : a ≤ N) (hb : b ≤ N)
    (hab : a ≠ b) : star (col N α β a) ⬝ᵥ col N α β b = 0 := by
  set L := Lad N (α * conj β) (conj α * β) (α * conj α - β * conj β) with hL
  have e1 : star (col N α β a) ⬝ᵥ (L *ᵥ col N α β b)
      = (((b : ℝ) - (N : ℝ) / 2 : ℝ) : ℂ) * (star (col N α β a) ⬝ᵥ col N α β b) := by
    rw [hL, col_eigen h hb, dotProduct_smul, smul_eq_mul]
  have e2 : star (col N α β a) ⬝ᵥ (L *ᵥ col N α β b)
      = (((a : ℝ) - (N : ℝ) / 2 : ℝ) : ℂ) * (star (col N α β a) ⬝ᵥ col N α β b) := by
    rw [dotProduct_mulVec]
    have : star (col N α β a) ᵥ* L = star ((((a : ℝ) - (N : ℝ) / 2 : ℝ) : ℂ) • col N α β a) := by
      rw [← col_eigen h ha, ← hL, star_mulVec, (frame_herm α β).eq]
    rw [this, star_smul, smul_dotProduct, smul_eq_mul, Complex.star_def, Complex.conj_ofReal]
  rw [e1] at e2
  have h3 : ((b : ℂ) - a) * (star (col N α β a) ⬝ᵥ col N α β b) = 0 := by
    push_cast at e2; linear_combination e2
  refine (mul_eq_zero.mp h3).resolve_left (sub_ne_zero.mpr fun e => hab ?_)
  exact_mod_cast e.symm

/-- A state in the frame of a star: coefficients `b` with `b 0 = 0`, and the moment identities. -/
theorem Anticoherent.expansion (h : Anticoherent N t ψ) (hN : 1 ≤ N) :
    ∃ α β : ℂ, α * conj α + β * conj β = 1 ∧ ∃ (b : ℕ → ℂ) (κ : ℝ), 0 < κ ∧ b 0 = 0 ∧
      ψ = ∑ a : Fin (N + 1), b a • col N α β a ∧
      ∀ g : ℝ[X], g.natDegree ≤ t → ∑ a : Fin (N + 1),
        Complex.normSq (b a) * len N α β a * g.eval ((a : ℕ) : ℝ)
          = κ * ∑ a : Fin (N + 1), g.eval ((a : ℕ) : ℝ) := by
  obtain ⟨α, β, hu, h0⟩ := exists_star hN ψ
  refine ⟨α, β, hu, ?_⟩
  set W := Wm N α β with hW
  set d : Fin (N + 1) → ℝ := fun a => len N α β a with hd
  have hdp : ∀ a, (d a : ℂ) ≠ 0 := fun a => by
    exact_mod_cast (len_pos hu (by omega : (a : ℕ) ≤ N)).ne'
  have hG : Wᴴ * W = diagonal fun a => (d a : ℂ) := by
    ext a b
    have e : (Wᴴ * W) a b = star (col N α β a) ⬝ᵥ col N α β b := rfl
    rw [e]
    rcases eq_or_ne a b with rfl | hab
    · rw [len_eq, diagonal_apply_eq]
    · rw [col_orth hu (by omega) (by omega) (fun e => hab (Fin.ext e)), diagonal_apply_ne _ hab]
  set φ := Wᴴ *ᵥ ψ with hφ
  set b : Fin (N + 1) → ℂ := fun a => φ a / d a with hb
  have hinv : (diagonal (fun a => ((d a : ℂ))⁻¹) * Wᴴ) * W = 1 := by
    rw [Matrix.mul_assoc, hG, diagonal_mul_diagonal, ← diagonal_one]
    congr 1; funext a; exact inv_mul_cancel₀ (hdp a)
  have hψ : ψ = W *ᵥ b := by
    have h1 : W * (diagonal (fun a => ((d a : ℂ))⁻¹) * Wᴴ) = 1 := mul_eq_one_comm.mp hinv
    have h2 : b = diagonal (fun a => ((d a : ℂ))⁻¹) *ᵥ φ := by
      funext a; rw [mulVec_diagonal, hb]; field_simp
    rw [h2, hφ, mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc, h1, one_mulVec]
  have hψ' : ψ = ∑ a : Fin (N + 1), b a • col N α β a := by
    funext i
    rw [hψ, Finset.sum_apply]
    simp only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun a _ => by rw [mul_comm]; rfl
  -- moments
  set L := Lad N (α * conj β) (conj α * β) (α * conj α - β * conj β) with hL
  have hpow : ∀ (k : ℕ) (a : Fin (N + 1)), L ^ k *ᵥ col N α β a
      = ((((a : ℕ) : ℝ) - (N : ℝ) / 2 : ℝ) : ℂ) ^ k • col N α β a := by
    intro k a
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', ← mulVec_mulVec, ih, mulVec_smul, hL, col_eigen hu (by omega), smul_smul]
      congr 1
  have hmom : ∀ k : ℕ, star ψ ⬝ᵥ (L ^ k *ᵥ ψ) = ∑ a : Fin (N + 1),
      ((Complex.normSq (b a) * d a : ℝ) : ℂ) * ((((a : ℕ) : ℝ) - (N : ℝ) / 2 : ℝ) : ℂ) ^ k := by
    intro k
    have e1 : L ^ k *ᵥ ψ = ∑ a : Fin (N + 1),
        (b a * ((((a : ℕ) : ℝ) - (N : ℝ) / 2 : ℝ) : ℂ) ^ k) • col N α β a := by
      conv_lhs => rw [hψ']
      rw [mulVec_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [mulVec_smul, hpow, smul_smul]
    have e2 : ∀ a : Fin (N + 1), star ψ ⬝ᵥ col N α β a = conj (b a) * d a := by
      intro a
      conv_lhs => rw [hψ']
      rw [star_sum, sum_dotProduct, Finset.sum_eq_single a]
      · rw [star_smul, smul_dotProduct, len_eq, smul_eq_mul]; rfl
      · intro c _ hc
        rw [star_smul, smul_dotProduct, col_orth hu (by omega) (by omega)
          (fun e => hc (Fin.ext e)), smul_zero]
      · simp
    rw [e1, dotProduct_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [dotProduct_smul, e2, smul_eq_mul]
    push_cast
    rw [Complex.normSq_eq_conj_mul_self]; ring
  obtain ⟨x, y, z, hxyz, hLn⟩ : ∃ x y z : ℝ, x ^ 2 + y ^ 2 + z ^ 2 = 1 ∧ nJ N x y z = L := by
    set p : ℂ := α * conj β with hp
    have hα : α * conj α = (Complex.normSq α : ℂ) := by
      rw [Complex.normSq_eq_conj_mul_self, mul_comm]
    have hβ : β * conj β = (Complex.normSq β : ℂ) := by
      rw [Complex.normSq_eq_conj_mul_self, mul_comm]
    have hsum : Complex.normSq α + Complex.normSq β = 1 := by
      rw [hα, hβ] at hu; exact_mod_cast hu
    have hpn : p.re ^ 2 + p.im ^ 2 = Complex.normSq α * Complex.normSq β := by
      rw [← Complex.normSq_conj β, ← Complex.normSq_mul, ← hp, Complex.normSq_apply]; ring
    refine ⟨2 * p.re, -2 * p.im, Complex.normSq α - Complex.normSq β, ?_, ?_⟩
    · have : (2 * p.re) ^ 2 + (-2 * p.im) ^ 2 = 4 * (Complex.normSq α * Complex.normSq β) := by
        rw [← hpn]; ring
      rw [this]
      linear_combination (Complex.normSq α + Complex.normSq β + 1) * hsum
    · rw [nJ_eq_Lad, hL, hα, hβ]
      have e1 : (((2 * p.re : ℝ) : ℂ) - ((-2 * p.im : ℝ) : ℂ) * Complex.I) / 2 = p := by
        conv_rhs => rw [← Complex.re_add_im p]
        push_cast; ring
      have e2 : (((2 * p.re : ℝ) : ℂ) + ((-2 * p.im : ℝ) : ℂ) * Complex.I) / 2 = conj α * β := by
        have : conj α * β = conj p := by rw [hp]; simp
        rw [this]; conv_rhs => rw [← Complex.re_add_im (conj p)]
        simp only [Complex.conj_re, Complex.conj_im]; push_cast; ring
      rw [e1, e2]; push_cast; rfl
  have hm2 : ∀ k ≤ t, ∑ a : Fin (N + 1), Complex.normSq (b a) * d a
        * (((a : ℕ) : ℝ) - (N : ℝ) / 2) ^ k
      = ∑ a : Fin (N + 1), Complex.normSq (ψ a) * (((a : ℕ) : ℝ) - (N : ℝ) / 2) ^ k := by
    intro k hk
    have hz : star ψ ⬝ᵥ (Jz N ^ k *ᵥ ψ) = ∑ a : Fin (N + 1),
        (Complex.normSq (ψ a) : ℂ) * (((a : ℕ) : ℂ) - (N : ℂ) / 2) ^ k := by
      rw [Jz_eq, diagonal_pow]
      simp only [dotProduct, mulVec_diagonal, Pi.star_apply, Pi.pow_apply]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Complex.normSq_eq_conj_mul_self, Complex.star_def]; ring
    have he : star ψ ⬝ᵥ (L ^ k *ᵥ ψ) = star ψ ⬝ᵥ (Jz N ^ k *ᵥ ψ) := by
      rcases Nat.eq_zero_or_pos k with rfl | hk1
      · simp
      · obtain ⟨c, hc⟩ := h.2 k hk1 hk
        rw [← hLn, hc x y z hxyz, ← hc 0 0 1 (by norm_num)]
        congr 3; simp [nJ]
    rw [hmom k, hz] at he
    apply Complex.ofReal_injective
    push_cast at he ⊢
    exact he
  have hbx : ∀ a : Fin (N + 1), (if ha : (a : ℕ) < N + 1 then b ⟨a, ha⟩ else 0) = b a :=
    fun a => dite_eq_left a.2
  refine ⟨fun a => if ha : a < N + 1 then b ⟨a, ha⟩ else 0, nrm ψ / (N + 1),
    div_pos (nrm_pos h.1) (by positivity), ?_, ?_, ?_⟩
  · have : φ 0 = 0 := h0
    simp only [hb]
    rw [dite_eq_left (Nat.succ_pos N)]
    have e : (⟨0, Nat.succ_pos N⟩ : Fin (N + 1)) = 0 := rfl
    rw [e, this, zero_div]
  · conv_lhs => rw [hψ']
    refine Finset.sum_congr rfl fun a _ => ?_
    change b a • _ = (if ha : (a : ℕ) < N + 1 then b ⟨a, ha⟩ else 0) • _
    rw [hbx a]
  · intro g hg
    rw [← h.uniform g hg, ← sum_eq_of_moments (fun a => Complex.normSq (b a) * d a)
      (fun a => Complex.normSq (ψ a)) ((N : ℝ) / 2) hm2 g hg]
    refine Finset.sum_congr rfl fun a _ => ?_
    change Complex.normSq (if ha : (a : ℕ) < N + 1 then b ⟨a, ha⟩ else 0) * _ * _ = _
    rw [hbx a]

/-! ### Rotation about the axis of the frame -/

lemma col_phase (α β ζ : ℂ) (a : ℕ) :
    col N (ζ * α) (ζ * β) a = (ζ ^ a * conj ζ ^ (N - a)) • col N α β a := by
  have e : frm (ζ * α) (ζ * β) a (N - a) = C (ζ ^ a * conj ζ ^ (N - a)) * frm α β a (N - a) := by
    unfold frm
    have e1 : C (ζ * α) * X + C (ζ * β) = C ζ * (C α * X + C β) := by
      simp only [map_mul]; ring
    have e2 : C (conj (ζ * α)) - C (conj (ζ * β)) * X
        = C (conj ζ) * (C (conj α) - C (conj β) * X) := by simp only [map_mul]; ring
    rw [e1, e2, mul_pow, mul_pow]; simp only [map_mul, map_pow]; ring
  funext i
  simp only [col, e, coeff_C_mul, Pi.smul_apply, smul_eq_mul]; ring

lemma unit_phase {α β ζ : ℂ} (h : α * conj α + β * conj β = 1) (hζ : ζ * conj ζ = 1) :
    (ζ * α) * conj (ζ * α) + (ζ * β) * conj (ζ * β) = 1 := by
  simp only [map_mul]; linear_combination (ζ * conj ζ) * h + hζ

/-- Roots of numbers of modulus one. -/
lemma exists_phase {w : ℂ} (hw : Complex.normSq w = 1) {n : ℕ} (hn : 0 < n) :
    ∃ ζ : ℂ, ζ ^ n = w ∧ ζ * conj ζ = 1 := by
  obtain ⟨ζ, hζ⟩ := IsAlgClosed.exists_pow_nat_eq w hn
  refine ⟨ζ, hζ, ?_⟩
  have h1 : Complex.normSq ζ ^ n = 1 := by rw [← map_pow, hζ, hw]
  have h2 : Complex.normSq ζ = 1 :=
    (pow_eq_one_iff_of_nonneg (Complex.normSq_nonneg _) hn.ne').mp h1
  rw [mul_comm, ← Complex.normSq_eq_conj_mul_self, h2]; simp

end AC
