module

public import Gichev.Extension.JordanInertia

@[expose] public section

noncomputable section
namespace ForgetDB.Harmonics.Signed.Gichev.Jordan
open LinearMap Module
variable {V : Type*} [AddCommGroup V] [Module ℝ V]
  (T : Module.End ℝ V)

/-- A complex structure self-adjoint for B takes positive subspaces
    to negative ones. The radical of B need not vanish. -/
theorem nonreal [FiniteDimensional ℝ V] (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (h : ∀ x y, B (T x) y = B x (T y)) (j : ∀ x, T (T x) = -x)
    (P : Submodule ℝ V) (pos : ∀ x ∈ P, x ≠ 0 → 0 < B x x) :
    2 * finrank ℝ P ≤ finrank ℝ V := by
  have E : P ⊓ P.map T = ⊥ := by
    refine eq_bot_iff.mpr fun x hx => ?_
    change x = 0
    by_contra hn
    have H := pos x hx.1 hn
    obtain ⟨y,hy,rfl⟩ := hx.2
    have K := pos y hy (by intro e; exact hn (by rw [e,map_zero]))
    rw [h,j,map_neg] at H
    exact (neg_lt_zero.mpr K).not_ge H.le
  let e : V ≃ₗ[ℝ] V := { T with
    invFun := fun x => - T x
    left_inv := fun x => by simp [j]
    right_inv := fun x => by simp [j] }
  have m : finrank ℝ (P.map T) = finrank ℝ P := LinearEquiv.finrank_map_eq e P
  have f := P.finrank_sup_add_finrank_inf_eq (P.map T)
  rw [E,m] at f
  simp at f
  have a := (P ⊔ P.map T : Submodule ℝ V).finrank_le
  omega

end ForgetDB.Harmonics.Signed.Gichev.Jordan
end
