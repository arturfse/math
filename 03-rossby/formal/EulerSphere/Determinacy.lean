module

public import EulerSphere.Mean
public import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
public import Mathlib.Topology.ContinuousMap.Weierstrass
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

@[expose] public section

/-!
# Rearrangements and moments

Two continuous functions on the sphere are rearrangements of each other if and only if
all their moments coincide.
-/

open MeasureTheory

noncomputable section
namespace EulerSphere

theorem moments_of_rearrangement {f g : Sphere → ℝ} (hf : Continuous f) (hg : Continuous g)
    (h : Rearrangement f g) (n : ℕ) : ∫ u, f u ^ n ∂area = ∫ u, g u ^ n ∂area := by
  have hm : area.map f = area.map g := by
    have : IsFiniteMeasure (area.map f) := Measure.isFiniteMeasure_map _ _
    have : IsFiniteMeasure (area.map g) := Measure.isFiniteMeasure_map _ _
    apply Measure.ext_of_Iic
    intro a
    rw [← Set.compl_Ioi, measure_compl measurableSet_Ioi (measure_ne_top _ _),
      measure_compl measurableSet_Ioi (measure_ne_top _ _),
      Measure.map_apply hf.measurable measurableSet_Ioi,
      Measure.map_apply hg.measurable measurableSet_Ioi,
      Measure.map_apply hf.measurable MeasurableSet.univ,
      Measure.map_apply hg.measurable MeasurableSet.univ]
    exact congrArg₂ _ rfl (h a)
  have hc : Continuous fun t : ℝ => t ^ n := continuous_pow n
  have e1 := integral_map (μ := area) hf.measurable.aemeasurable
    (f := fun t : ℝ => t ^ n) hc.aestronglyMeasurable
  have e2 := integral_map (μ := area) hg.measurable.aemeasurable
    (f := fun t : ℝ => t ^ n) hc.aestronglyMeasurable
  rw [← e1, ← e2, hm]

theorem integral_polynomial {f g : Sphere → ℝ} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ n : ℕ, ∫ u, f u ^ n ∂area = ∫ u, g u ^ n ∂area) (p : Polynomial ℝ) :
    ∫ u, p.eval (f u) ∂area = ∫ u, p.eval (g u) ∂area := by
  have key (k : Sphere → ℝ) (hk : Continuous k) :
      ∫ u, p.eval (k u) ∂area = ∑ i ∈ Finset.range (p.natDegree + 1),
        p.coeff i * ∫ u, k u ^ i ∂area := by
    simp only [Polynomial.eval_eq_sum_range]
    rw [integral_finsetSum]
    · refine Finset.sum_congr rfl fun i _ => integral_const_mul _ _
    · intro i _
      exact integrable_of_continuous (continuous_const.mul (hk.pow i))
  rw [key f hf, key g hg]
  exact Finset.sum_congr rfl fun i _ => by rw [h i]

theorem rearrangement_of_moments {f g : Sphere → ℝ} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ n : ℕ, ∫ u, f u ^ n ∂area = ∫ u, g u ^ n ∂area) : Rearrangement f g := by
  obtain ⟨A, hA⟩ : ∃ A, ∀ u, |f u| ≤ A := by
    obtain ⟨A, hA⟩ := (isCompact_range hf).isBounded.exists_norm_le
    exact ⟨A, fun u => hA _ ⟨u, rfl⟩⟩
  obtain ⟨B, hB⟩ : ∃ B, ∀ u, |g u| ≤ B := by
    obtain ⟨B, hB⟩ := (isCompact_range hg).isBounded.exists_norm_le
    exact ⟨B, fun u => hB _ ⟨u, rfl⟩⟩
  have hm : area.map f = area.map g := by
    have : IsFiniteMeasure (area.map f) := Measure.isFiniteMeasure_map _ _
    have : IsFiniteMeasure (area.map g) := Measure.isFiniteMeasure_map _ _
    apply ext_of_forall_integral_eq_of_IsFiniteMeasure
    intro φ
    have hφ : Continuous φ := φ.continuous
    rw [integral_map hf.measurable.aemeasurable hφ.aestronglyMeasurable,
      integral_map hg.measurable.aemeasurable hφ.aestronglyMeasurable]
    by_contra hne
    set D := |∫ u, φ (f u) ∂area - ∫ u, φ (g u) ∂area| with hD
    have hDp : 0 < D := abs_pos.mpr (sub_ne_zero.mpr hne)
    set T := area.real Set.univ with hT
    have hTp : 0 < T := area_pos
    obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn (-(max A B)) (max A B) φ
      hφ.continuousOn (D / (4 * T)) (by positivity)
    have near (k : Sphere → ℝ) (hk : Continuous k) (hb : ∀ u, |k u| ≤ max A B) :
        |∫ u, p.eval (k u) ∂area - ∫ u, φ (k u) ∂area| ≤ D / 4 := by
      have hi := integral_sub (μ := area) (f := fun u => p.eval (k u)) (g := fun u => φ (k u))
        (integrable_of_continuous (p.continuous.comp hk))
        (integrable_of_continuous (hφ.comp hk))
      rw [← hi]
      have hn := norm_integral_le_of_norm_le_const (μ := area)
        (f := fun u => p.eval (k u) - φ (k u)) (C := D / (4 * T))
        (Filter.Eventually.of_forall fun u => (hp (k u) (abs_le.mp (hb u))).le)
      calc _ ≤ D / (4 * T) * T := hn
        _ = D / 4 := by field_simp
    have h1 := near f hf fun u => (hA u).trans (le_max_left _ _)
    have h2 := near g hg fun u => (hB u).trans (le_max_right _ _)
    rw [integral_polynomial hf hg h p] at h1
    have h3 : D ≤ D / 4 + D / 4 := by
      rw [hD]
      calc _ = |(∫ u, p.eval (g u) ∂area - ∫ u, φ (g u) ∂area)
            - (∫ u, p.eval (g u) ∂area - ∫ u, φ (f u) ∂area)| := by congr 1; ring
        _ ≤ _ := (abs_sub _ _).trans (add_le_add h2 h1)
    linarith
  intro s
  have e := congrArg (fun μ : Measure ℝ => μ (Set.Ioi s)) hm
  simp only [Measure.map_apply hf.measurable measurableSet_Ioi,
    Measure.map_apply hg.measurable measurableSet_Ioi] at e
  exact e

end EulerSphere
