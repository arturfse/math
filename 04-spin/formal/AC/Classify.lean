module

public import AC.Main
public import AC.PlatonicFive

@[expose] public section

/-!
# Classification of the states that attain the bound, in terms of polynomials
-/

namespace AC
open Matrix Polynomial ComplexConjugate

variable {N : ℕ}

lemma IsRotated.coeffs {f : ℕ → ℂ} {ψ : Fin (N + 1) → ℂ} (h : IsRotated N f ψ) :
    ∃ c α β : ℂ, c ≠ 0 ∧ α * conj α + β * conj β = 1 ∧ ∀ i : Fin (N + 1),
      ψ i = c * (S N i : ℂ)
        * (∑ a : Fin (N + 1), C (f a) * frm α β a (N - a)).coeff i := by
  obtain ⟨c, hc, α, β, hu, hψ⟩ := h
  refine ⟨c, α, β, hc, hu, fun i => ?_⟩
  rw [hψ, Finset.sum_apply, finsetSum_coeff, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul, col, coeff_C_mul]; ring

/-- The homogeneous form of the extremal state of order `t`, in the two linear forms `u`, `w`. -/
noncomputable def plat (t : ℕ) (u w : ℂ[X]) : ℂ[X] :=
  if t = 1 then u * w
  else if t = 2 then C (2 * ((√2 : ℝ) : ℂ)) * u * w ^ 3 + u ^ 4
  else if t = 3 then u * w ^ 5 - u ^ 5 * w
  else u * w ^ 11 + 11 * u ^ 6 * w ^ 6 - u ^ 11 * w

/-- **Uniqueness.** A state that attains the bound is a rotated copy of the antipodal pair
(`t = 1`), the regular tetrahedron (`t = 2`), octahedron (`t = 3`) or icosahedron (`t = 5`). -/
theorem tight_unique {t : ℕ} (ht : 1 ≤ t) {ψ : Fin ((t + 2) ^ 2 / 4 + 1) → ℂ}
    (h : Anticoherent ((t + 2) ^ 2 / 4) t ψ) :
    ∃ c α β : ℂ, c ≠ 0 ∧ α * conj α + β * conj β = 1 ∧ ∀ i : Fin ((t + 2) ^ 2 / 4 + 1),
      ψ i = c * (S ((t + 2) ^ 2 / 4) i : ℂ)
        * (plat t (C α * X + C β) (C (conj α) - C (conj β) * X)).coeff i := by
  rcases tight_necessary ht h with rfl | rfl | rfl | rfl
  · obtain ⟨c, α, β, hc, hu, hi⟩ := (unique_one h).coeffs
    refine ⟨c, α, β, hc, hu, fun i => (hi i).trans ?_⟩
    have e : ∑ a : Fin (2 + 1), C (f2 a) * frm α β a (2 - a)
        = plat 1 (C α * X + C β) (C (conj α) - C (conj β) * X) := by
      simp [Fin.sum_univ_succ, f2, frm, plat]
    rw [e]; rfl
  · obtain ⟨c, α, β, hc, hu, hi⟩ := (unique_two h).coeffs
    refine ⟨c, α, β, hc, hu, fun i => (hi i).trans ?_⟩
    have e : ∑ a : Fin (4 + 1), C (f4 a) * frm α β a (4 - a)
        = plat 2 (C α * X + C β) (C (conj α) - C (conj β) * X) := by
      simp [Fin.sum_univ_succ, f4, frm, plat]
      ring
    rw [e]; rfl
  · obtain ⟨c, α, β, hc, hu, hi⟩ := (unique_three h).coeffs
    refine ⟨c, α, β, hc, hu, fun i => (hi i).trans ?_⟩
    have e : ∑ a : Fin (6 + 1), C (f6 a) * frm α β a (6 - a)
        = plat 3 (C α * X + C β) (C (conj α) - C (conj β) * X) := by
      simp [Fin.sum_univ_succ, f6, frm, plat]
      generalize C α * X + C β = u
      generalize C (conj α) - C (conj β) * X = w
      ring
    rw [e]; rfl
  · obtain ⟨c, α, β, hc, hu, hi⟩ := (unique_five h).coeffs
    refine ⟨c, α, β, hc, hu, fun i => (hi i).trans ?_⟩
    have e : ∑ a : Fin (12 + 1), C (f12 a) * frm α β a (12 - a)
        = plat 5 (C α * X + C β) (C (conj α) - C (conj β) * X) := by
      have h11 : (C (11 : ℂ) : ℂ[X]) = 11 := map_ofNat C 11
      simp [Fin.sum_univ_succ, f12, frm, plat, h11]
      generalize C α * X + C β = u
      generalize C (conj α) - C (conj β) * X = w
      ring
    rw [e]; rfl

end AC
