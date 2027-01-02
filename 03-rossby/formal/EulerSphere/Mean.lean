module

public import EulerSphere.Statement
public import Mathlib.Topology.Algebra.MvPolynomial
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Algebra.MvPolynomial.Derivation
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.FinCases

@[expose] public section

/-!
# Integration of polynomials over the sphere

Rotation invariance of the area measure and integration by parts for the rotation
generators. Adapted from `Angular/Rotation.lean` and `Angular/Generator.lean` of the
Gichev-GCD library (A. Arslanov), rewritten so that it depends on Mathlib only.
-/

open MeasureTheory MvPolynomial Real
open scoped Pointwise

noncomputable section
namespace EulerSphere

instance : IsFiniteMeasure area := by unfold area; infer_instance

theorem area_pos : 0 < area.real Set.univ := by
  have : NeZero area := ⟨Measure.toSphere_ne_zero _⟩
  exact measureReal_univ_pos

theorem coord_continuous (i : Fin 3) : Continuous fun u : Sphere => u.val i :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp continuous_subtypeVal

theorem value_continuous (p : R) : Continuous (value p) :=
  (MvPolynomial.continuous_eval p).comp (continuous_pi coord_continuous)

theorem integrable_of_continuous {f : Sphere → ℝ} (hf : Continuous f) : Integrable f area :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem value_integrable (p : R) : Integrable (value p) area :=
  integrable_of_continuous (value_continuous p)

/-- The integral of a polynomial over the sphere, as a linear functional. -/
def I : R →ₗ[ℝ] ℝ where
  toFun p := ∫ u, value p u ∂area
  map_add' p q := by
    have he : value (p + q) = fun u => value p u + value q u := by funext u; exact map_add _ _ _
    rw [he, integral_add (value_integrable p) (value_integrable q)]
  map_smul' r p := by
    have he : value (r • p) = fun u => r * value p u := by
      funext u; simp [value, smul_eval]
    rw [he, integral_const_mul]; rfl

theorem I_def (p : R) : I p = ∫ u, value p u ∂area := rfl

theorem I_C_mul (a : ℝ) (p : R) : I (C a * p) = a * I p := by
  rw [← smul_eq_C_mul, map_smul, smul_eq_mul]

theorem I_one : I 1 = area.real Set.univ := by
  rw [I_def]
  have he : value 1 = fun _ => 1 := by funext u; simp [value]
  rw [he, integral_const]; simp

theorem on_sphere (u : Sphere) : u.val 0 ^ 2 + u.val 1 ^ 2 + u.val 2 ^ 2 = 1 := by
  have hn := u.property
  rw [Metric.mem_sphere, dist_zero_right] at hn
  rw [← Fin.sum_univ_three (fun i => u.val i ^ 2), ← EuclideanSpace.real_norm_sq_eq, hn, one_pow]

/-- Polynomials that agree on the sphere have the same integral. -/
theorem I_congr {p q : R}
    (h : ∀ x y z : ℝ, x ^ 2 + y ^ 2 + z ^ 2 = 1 → eval ![x, y, z] p = eval ![x, y, z] q) :
    I p = I q := by
  rw [I_def, I_def]
  congr 1
  funext u
  have he : (fun i => u.val i) = ![u.val 0, u.val 1, u.val 2] := by
    funext i; fin_cases i <;> rfl
  rw [value, value, he]
  exact h _ _ _ (on_sphere u)

theorem move_measurePreserving (L : Space ≃ₗᵢ[ℝ] Space) :
    MeasurePreserving (move L) area area := by
  have hm : Measurable (move L) :=
    (L.continuous.comp continuous_subtypeVal).subtype_mk _ |>.measurable
  refine ⟨hm, ?_⟩
  ext s hs
  rw [Measure.map_apply hm hs, area, Measure.toSphere_apply' _ (hm hs),
    Measure.toSphere_apply' _ hs]
  have he : Set.Ioo (0:ℝ) 1 • (Subtype.val '' (move L ⁻¹' s)) =
      L ⁻¹' (Set.Ioo (0:ℝ) 1 • (Subtype.val '' s)) := by
    ext w
    constructor
    · rintro ⟨r, hr, _, ⟨u, hu, rfl⟩, rfl⟩
      exact ⟨r, hr, L u.val, ⟨move L u, hu, rfl⟩, (L.map_smul r u.val).symm⟩
    · rintro ⟨r, hr, _, ⟨u, hu, rfl⟩, he⟩
      have hh : move L (move L.symm u) = u := Subtype.ext (L.apply_symm_apply _)
      refine ⟨r, hr, L.symm u.val, ⟨move L.symm u, ?_, rfl⟩, ?_⟩
      · exact Set.mem_preimage.mpr (hh.symm ▸ hu)
      · apply L.injective
        rw [L.map_smul, L.apply_symm_apply]
        exact he
  rw [he, L.measurePreserving.measure_preimage_emb L.toHomeomorph.measurableEmbedding]

theorem integral_move (L : Space ≃ₗᵢ[ℝ] Space) {f : Sphere → ℝ} (hf : Continuous f) :
    (∫ u, f (move L u) ∂area) = ∫ u, f u ∂area := by
  have h := move_measurePreserving L
  rw [← integral_map h.measurable.aemeasurable hf.aestronglyMeasurable, h.map_eq]

/-- Rotation by the angle `t` in the coordinate plane `(i, j)`. -/
def spin (i j : Fin 3) (t : ℝ) (u : Space) : Space :=
  WithLp.toLp 2 (fun k =>
    if k = i then cos t * u i + sin t * u j
    else if k = j then cos t * u j - sin t * u i else u k)

theorem spin_norm {i j : Fin 3} (hne : i ≠ j) (t : ℝ) (u : Space) :
    ‖spin i j t u‖ = ‖u‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
  let a := (cos t * u i + sin t * u j)^2 - u i ^ 2
  let b := (cos t * u j - sin t * u i)^2 - u j ^ 2
  have he (k : Fin 3) : (spin i j t u k)^2 = (u k)^2 +
      (if k = i then a else 0) + (if k = j then b else 0) := by
    by_cases hi : k = i
    · subst k
      simp [spin, hne, a]
    by_cases hj : k = j
    · subst k
      simp [spin, hne.symm, b]
    · simp [spin, hi, hj]
  have sum : a+b = 0 := by
    calc
      _ = (sin t ^ 2 + cos t ^ 2 - 1) * (u i ^ 2 + u j ^ 2) := by unfold a b; ring
      _ = 0 := by rw [sin_sq_add_cos_sq, sub_self, zero_mul]
  simp only [he, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [add_assoc, sum, add_zero]

def rotation {i j : Fin 3} (hne : i ≠ j) (t : ℝ) : Space ≃ₗᵢ[ℝ] Space :=
  LinearIsometryEquiv.ofSurjective
    { toFun := spin i j t
      map_add' := by
        intro u v
        ext k
        simp only [spin, PiLp.add_apply]
        split_ifs <;> ring
      map_smul' := by
        intro r u
        ext k
        simp only [spin, PiLp.smul_apply, RingHom.id_apply, smul_eq_mul]
        split_ifs <;> ring
      norm_map' := spin_norm hne t }
    (by
      intro u
      refine ⟨spin i j (-t) u, ?_⟩
      change spin i j t (spin i j (-t) u) = _
      ext k
      by_cases hi : k = i
      · subst k
        simp only [spin, ite_true, ite_eq_right hne.symm, cos_neg, sin_neg]
        linear_combination u i * sin_sq_add_cos_sq t
      by_cases hj : k = j
      · subst k
        simp only [spin, ite_true, ite_eq_right hne.symm, cos_neg, sin_neg]
        linear_combination u j * sin_sq_add_cos_sq t
      · simp [spin, hi, hj])

theorem rotation_apply {i j : Fin 3} (hne : i ≠ j) (t : ℝ) (u : Space) :
    rotation hne t u = spin i j t u := rfl

def coordinate (i j : Fin 3) (t : ℝ) (k : Fin 3) : R :=
  if k = i then C (cos t) * X i + C (sin t) * X j
  else if k = j then C (cos t) * X j - C (sin t) * X i else X k

def act (i j : Fin 3) (t : ℝ) : R →ₐ[ℝ] R := aeval (coordinate i j t)

theorem act_zero (i j : Fin 3) (p : R) : act i j 0 p = p := by
  induction p using MvPolynomial.induction_on with
  | C a => rw [act, aeval_C, algebraMap_eq]
  | add p q hp hq => rw [map_add, hp, hq]
  | mul_X p k hp =>
    rw [map_mul, hp, act, aeval_X]
    unfold coordinate
    split_ifs <;> subst_vars <;> simp

theorem eval_subst (f : Fin 3 → R) (u : Fin 3 → ℝ) (p : R) :
    eval u (aeval f p) = eval (fun k => eval u (f k)) p := by
  induction p using MvPolynomial.induction_on with
  | C a => rw [aeval_C, algebraMap_eq, eval_C, eval_C]
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | mul_X p k hp => rw [map_mul, map_mul, map_mul, hp, aeval_X, eval_X]

theorem act_invariant {i j : Fin 3} (hne : i ≠ j) (t : ℝ) (p : R) :
    I (act i j t p) = I p := by
  have he : value (act i j t p) = fun u => value p (move (rotation hne t) u) := by
    funext u
    rw [value, value, act, eval_subst]
    congr 2
    funext k
    change eval _ (coordinate i j t k) = spin i j t u.val k
    simp [coordinate, spin, apply_ite (eval _)]
  rw [I_def, he, integral_move _ (value_continuous p)]
  rfl

theorem gen_apply (i j : Fin 3) (p : R) : gen i j p = X j * pderiv i p - X i * pderiv j p := by
  simp [gen]

theorem derivative_act {i j : Fin 3} (hne : i ≠ j) (p q : R) :
    HasDerivAt (fun t => I (q * act i j t p)) (I (q * gen i j p)) 0 := by
  induction p using MvPolynomial.induction_on generalizing q with
  | C a =>
    simp only [act, aeval_C, algebraMap_eq, gen_apply, pderiv_C, mul_zero, sub_zero, map_zero]
    exact hasDerivAt_const _ _
  | add p r hp hr =>
    simp only [map_add, mul_add]
    exact (hp q).add (hr q)
  | mul_X p k hp =>
    have gx : gen i j (X k) =
        if k = i then X j else if k = j then -X i else 0 := by
      rw [gen_apply]
      by_cases hi : k = i
      · subst k
        simp [pderiv_X, hne]
      by_cases hj : k = j
      · subst k
        simp [pderiv_X, hne.symm]
      · simp [pderiv_X, hi, hj]
    have ha (t : ℝ) : act i j t (p * X k) = act i j t p * coordinate i j t k := by
      rw [map_mul, act, aeval_X]
    have gm : gen i j (p * X k) = gen i j p * X k + p * gen i j (X k) := by
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]; ring
    rw [gm, gx]
    simp only [ha]
    by_cases hi : k = i
    · subst k
      simp only [coordinate, ite_true]
      have h := ((hasDerivAt_cos 0).mul (hp (q * X i))).add
        ((hasDerivAt_sin 0).mul (hp (q * X j)))
      convert h using 1
      · funext t
        change _ = cos t * I _ + sin t * I _
        rw [← I_C_mul, ← I_C_mul, ← map_add]
        congr 1
        ring
      · simp only [sin_zero, cos_zero, act_zero, neg_zero, zero_mul, one_mul, add_zero, zero_add]
        rw [← map_add]
        congr 1
        ring
    by_cases hj : k = j
    · subst k
      simp only [coordinate, ite_true, ite_eq_right hne.symm]
      have h := ((hasDerivAt_cos 0).mul (hp (q * X j))).sub
        ((hasDerivAt_sin 0).mul (hp (q * X i)))
      convert h using 1
      · funext t
        change _ = cos t * I _ - sin t * I _
        rw [← I_C_mul, ← I_C_mul, ← map_sub]
        congr 1
        ring
      · simp only [sin_zero, cos_zero, act_zero, neg_zero, zero_mul, one_mul, add_zero, zero_add]
        rw [← map_sub]
        congr 1
        ring
    · simp only [coordinate, ite_eq_right hi, ite_eq_right hj, mul_zero, add_zero]
      convert hp (q * X k) using 1
      · funext t
        congr 1
        ring
      · congr 1
        ring

/-- Integration by parts: the integral of a rotation derivative vanishes. -/
theorem I_gen {i j : Fin 3} (hne : i ≠ j) (p : R) : I (gen i j p) = 0 := by
  have h := derivative_act hne p 1
  simp only [one_mul, act_invariant hne] at h
  exact h.unique (hasDerivAt_const _ _)

end EulerSphere
