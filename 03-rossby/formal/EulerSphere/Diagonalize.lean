module

public import EulerSphere.Flip
public import Mathlib.Analysis.Matrix.Spectrum

@[expose] public section

/-!
# Diagonalizing the quadratic part of a degree-two state

After a rotation the state `sin θ + Y` becomes `Σ bᵢxᵢ + Σ lᵢxᵢ²`; the four invariants
`p = tr A²`, `q = tr A³`, `r = ⟨A e₃, e₃⟩`, `s = |A e₃|²` are expressed through `bᵢ², lᵢ`.
-/

open MeasureTheory Matrix

noncomputable section
namespace EulerSphere

/-- The traceless symmetric matrix of a degree-two harmonic. -/
def symm (Y : Coeffs) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![-Y.a + Y.d, Y.e, Y.b; Y.e, -Y.a - Y.d, Y.c; Y.b, Y.c, 2 * Y.a]

def invP (Y : Coeffs) : ℝ := 6 * Y.a ^ 2 + 2 * (Y.b ^ 2 + Y.c ^ 2) + 2 * (Y.d ^ 2 + Y.e ^ 2)
def invQ (Y : Coeffs) : ℝ := 6 * Y.a ^ 3 + 3 * Y.a * (Y.b ^ 2 + Y.c ^ 2)
  + 3 * (Y.d * (Y.b ^ 2 - Y.c ^ 2) + 2 * Y.b * Y.c * Y.e) - 6 * Y.a * (Y.d ^ 2 + Y.e ^ 2)
def invR (Y : Coeffs) : ℝ := 2 * Y.a
def invS (Y : Coeffs) : ℝ := 4 * Y.a ^ 2 + (Y.b ^ 2 + Y.c ^ 2)

theorem symm_isHermitian (Y : Coeffs) : (symm Y).IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [symm, Matrix.conjTranspose]

theorem symm_trace (Y : Coeffs) : (symm Y).trace = 0 := by
  simp [symm, Matrix.trace, Fin.sum_univ_three]; ring

theorem symm_sq_trace (Y : Coeffs) : (symm Y * symm Y).trace = invP Y := by
  simp [symm, Matrix.trace, Fin.sum_univ_three, invP]; ring

theorem symm_cube_trace (Y : Coeffs) : (symm Y * symm Y * symm Y).trace = invQ Y := by
  simp [symm, Matrix.trace, Fin.sum_univ_three, invQ]; ring

theorem symm_22 (Y : Coeffs) : symm Y 2 2 = invR Y := by simp [symm, invR]

theorem symm_sq_22 (Y : Coeffs) : (symm Y * symm Y) 2 2 = invS Y := by
  simp [symm, Fin.sum_univ_three, Matrix.mul_apply, invS]; ring

theorem wave_quad (Y : Coeffs) (x : Sphere) :
    wave 1 Y x = x.val 2 + (fun i => x.val i) ⬝ᵥ (symm Y *ᵥ fun i => x.val i) := by
  have h := on_sphere x
  simp [wave, harmonic, symm, dotProduct, mulVec, Fin.sum_univ_three]
  linear_combination Y.a * h

theorem exists_spectral (Y : Coeffs) : ∃ (L : Space ≃ₗᵢ[ℝ] Space) (U : Matrix (Fin 3) (Fin 3) ℝ)
    (l : Fin 3 → ℝ), (∀ (u : Space) (j : Fin 3), L u j = (U *ᵥ fun i => u i) j) ∧
      Uᵀ * U = 1 ∧ U * Uᵀ = 1 ∧ symm Y = U * Matrix.diagonal l * Uᵀ := by
  have hA := symm_isHermitian Y
  let W := hA.eigenvectorUnitary
  have hs : star (W : Matrix (Fin 3) (Fin 3) ℝ) = (W : Matrix (Fin 3) (Fin 3) ℝ)ᵀ := by
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
  refine ⟨hA.eigenvectorBasis.repr.symm, W, hA.eigenvalues, ?_, ?_, ?_, ?_⟩
  · intro u j
    rw [← OrthonormalBasis.sum_repr_symm]
    simp only [mulVec, dotProduct, Fin.sum_univ_three]
    simp [W, Matrix.IsHermitian.eigenvectorUnitary_apply]
    ring
  · rw [← hs]; exact Unitary.coe_star_mul_self W
  · rw [← hs]; exact Unitary.coe_mul_star_self W
  · have h := hA.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply, hs] at h
    simpa using h

theorem exists_diagonal (Y : Coeffs) :
    ∃ (L : Space ≃ₗᵢ[ℝ] Space) (b0 b1 b2 l0 l1 l2 : ℝ),
      (∀ u, wave 1 Y (move L u) = diagonal b0 b1 b2 l0 l1 l2 u) ∧
      l0 + l1 + l2 = 0 ∧ b0 ^ 2 + b1 ^ 2 + b2 ^ 2 = 1 ∧
      invP Y = l0 ^ 2 + l1 ^ 2 + l2 ^ 2 ∧ invQ Y = l0 ^ 3 + l1 ^ 3 + l2 ^ 3 ∧
      invR Y = b0 ^ 2 * l0 + b1 ^ 2 * l1 + b2 ^ 2 * l2 ∧
      invS Y = b0 ^ 2 * l0 ^ 2 + b1 ^ 2 * l1 ^ 2 + b2 ^ 2 * l2 ^ 2 := by
  obtain ⟨L, U, l, hL, h1, h2, hA⟩ := exists_spectral Y
  have sq : symm Y * symm Y = U * (Matrix.diagonal l * Matrix.diagonal l) * Uᵀ := by
    rw [hA]
    calc _ = U * Matrix.diagonal l * (Uᵀ * U) * Matrix.diagonal l * Uᵀ := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [h1]; simp only [Matrix.mul_assoc, Matrix.one_mul]
  have cube : symm Y * symm Y * symm Y = U * (Matrix.diagonal l * Matrix.diagonal l * Matrix.diagonal l) * Uᵀ := by
    rw [sq]
    conv_lhs => rw [hA]
    calc _ = U * (Matrix.diagonal l * Matrix.diagonal l) * (Uᵀ * U) * Matrix.diagonal l * Uᵀ := by
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [h1]; simp only [Matrix.mul_assoc, Matrix.one_mul]
  have tr (X : Matrix (Fin 3) (Fin 3) ℝ) : (U * X * Uᵀ).trace = X.trace := by
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, h1, Matrix.one_mul]
  refine ⟨L, U 2 0, U 2 1, U 2 2, l 0, l 1, l 2, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro u
    have hx : (fun i => (move L u).val i) = U *ᵥ fun i => u.val i := by
      funext j; exact hL u.val j
    rw [wave_quad, hx]
    have h3 : (move L u).val 2 = (U *ᵥ fun i => u.val i) 2 := hL u.val 2
    rw [h3]
    have h4 : (U *ᵥ fun i => u.val i) ⬝ᵥ (symm Y *ᵥ (U *ᵥ fun i => u.val i)) =
        (fun i => u.val i) ⬝ᵥ (Matrix.diagonal l *ᵥ fun i => u.val i) := by
      have h5 : Uᵀ * symm Y * U = Matrix.diagonal l := by
        rw [hA]
        calc _ = (Uᵀ * U) * Matrix.diagonal l * (Uᵀ * U) := by simp only [Matrix.mul_assoc]
          _ = _ := by rw [h1, Matrix.one_mul, Matrix.mul_one]
      rw [← h5, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec _ Uᵀ,
        Matrix.vecMul_transpose]
    rw [h4]
    simp [mulVec, dotProduct, Fin.sum_univ_three, diagonal]
    ring
  · have h := symm_trace Y
    rw [hA, tr] at h
    simpa [Matrix.trace, Fin.sum_univ_three] using h
  · have h := congrFun (congrFun h2 2) 2
    simp [Matrix.mul_apply, Fin.sum_univ_three] at h
    linear_combination h
  · rw [← symm_sq_trace, sq, tr]
    simp [Matrix.trace, Fin.sum_univ_three]; ring
  · rw [← symm_cube_trace, cube, tr]
    simp [Matrix.trace, Fin.sum_univ_three]; ring
  · rw [← symm_22, hA]
    simp [Matrix.mul_apply, Fin.sum_univ_three, Matrix.diagonal]; ring
  · rw [← symm_sq_22, sq]
    simp [Matrix.mul_apply, Fin.sum_univ_three, Matrix.diagonal]; ring

end EulerSphere
