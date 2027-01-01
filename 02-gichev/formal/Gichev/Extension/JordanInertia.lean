module

public import Gichev.Extension.JordanTail

@[expose] public section

noncomputable section
namespace ForgetDB.Harmonics.Signed.Gichev.Jordan
open LinearMap Module
variable {V : Type*} [AddCommGroup V] [Module ℝ V]
  (T : Module.End ℝ V)

variable (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
  (h : ∀ x y, B (T x) y = B x (T y))
include h

lemma transfer (i : ℕ) (x y : V) : B ((T^i) x) y = B x ((T^i) y) := by
  induction i generalizing x y with
  | zero => simp
  | succ i ih =>
    rw [pow_succ]
    change B ((T^i) (T x)) y = B x ((T^i) (T y))
    rw [ih,h]
    change B x ((T * T^i) y) = B x ((T^i * T) y)
    rw [←pow_succ',←pow_succ]

theorem isotropic {x y : V} (hx : x ∈ tailSpace T) (hy : y ∈ tailSpace T) :
    B x y = 0 := by
  refine Submodule.iSup_induction _ (motive:=fun x => B x y = 0) hx ?_
    (by simp) (fun u v a b => by simp [a,b])
  intro i x hx
  refine Submodule.iSup_induction _ (motive:=fun y => B x y = 0) hy ?_
    (by simp) (fun u v a b => by simp [a,b])
  intro j y hy
  rcases le_total i j with hi|hj
  · have z := mem_ker.mp (le_kernel T hi hx.2)
    obtain ⟨b,rfl⟩ := hy.1
    rw [←transfer T B h,z]; simp
  · have z := mem_ker.mp (le_kernel T hj hy.2)
    obtain ⟨a,rfl⟩ := hx.1
    rw [transfer T B h,z]; simp

/-- The inertia estimate needs neither a nondegenerate pairing nor
    a choice of Jordan basis. -/
theorem inertia [FiniteDimensional ℝ V] (nil : IsNilpotent T)
    (P : Submodule ℝ V) (pos : ∀ x ∈ P, x ≠ 0 → 0 < B x x) :
    2 * finrank ℝ P ≤ finrank ℝ V + finrank ℝ (LinearMap.ker T) := by
  have E : P ⊓ tailSpace T = ⊥ := by
    refine eq_bot_iff.mpr fun x hx => ?_
    change x = 0
    by_contra hn
    exact (pos x hx.1 hn).ne' (isotropic T B h hx.2 hx.2)
  have f := P.finrank_sup_add_finrank_inf_eq (tailSpace T)
  rw [E] at f
  simp at f
  have a := (P ⊔ tailSpace T : Submodule ℝ V).finrank_le
  have b := half_rank T nil
  have c := T.finrank_range_add_finrank_ker
  omega


end ForgetDB.Harmonics.Signed.Gichev.Jordan
end
