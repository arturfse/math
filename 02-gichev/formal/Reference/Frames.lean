module
public import Reference.Affine

-- Comparator reference only. Changes of frame at a point of the sphere.
@[expose] public section
noncomputable section
open Finset Filter Topology
open scoped ContDiff
namespace ForgetDB.Harmonics.Law
open Signed
structure Frames where
  axis : Sphere → Fin 3 → Space
  ortho : ∀ z, Orthonormal ℝ (axis z)
  north : ∀ z, axis z 2 = z.val
def inFrame (T : Frames) (z : Sphere) (f : Form) : Form :=
  MvPolynomial.aeval (fun i => ∑ j,
    MvPolynomial.C (T.axis z j i) * MvPolynomial.X j) f
end ForgetDB.Harmonics.Law
namespace ForgetDB.Harmonics.Angular.Cartesian
open MvPolynomial Signed
def move (L : Space ≃ₗᵢ[ℝ] Space) (u : Sphere) : Sphere :=
  ⟨L u.val, by
    have hu := u.property
    rw [Metric.mem_sphere, dist_zero_right] at hu ⊢
    rw [L.norm_map, hu]⟩
def axes (e : Fin 3 → Space) (i : Fin 3) : R :=
  ∑ j, C (e j i) * X j
def frames : Law.Frames := by
  let e := EuclideanSpace.basisFun (Fin 3) ℝ
  let L (u : Sphere) := Submodule.reflection (ℝ ∙ (e 2 - u.val))ᗮ
  refine ⟨fun u => L u ∘ e, fun u => e.orthonormal.comp_linearIsometryEquiv (L u), ?_⟩
  intro u
  change L u (e 2) = u.val
  apply Submodule.reflection_sub
  rw [e.orthonormal.1]
  simp
def frameBasis (e : Fin 3 → Space) (he : Orthonormal ℝ e) :
    OrthonormalBasis (Fin 3) ℝ Space :=
  OrthonormalBasis.mk he
    (he.linearIndependent.span_eq_top_of_card_eq_finrank' (by simp [Signed.Space])).ge
end ForgetDB.Harmonics.Angular.Cartesian
namespace ForgetDB.Harmonics.Signed
open Angular.Cartesian
def axesRotation (T : Law.Frames) (u : Sphere) := (frameBasis _ (T.ortho u)).repr
end ForgetDB.Harmonics.Signed
