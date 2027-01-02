module

public import EulerSphere.Sharp

@[expose] public section

/-!
Stationary polynomial flows on the unit sphere.  The oriented tangent
velocity is x × ∇P, up to the conventional global sign. The Laplace
operator is the sum of squares of infinitesimal rotations.
-/
open MeasureTheory MvPolynomial
noncomputable section
namespace EulerSphere
namespace Steady

theorem scalar_identity (ω s : ℝ) : vort ω (stream ω s) = -6 * stream ω s := by
  have h2 (i j : Fin 3) : gen i j 2 = 0 := by simpa only [map_ofNat] using gen_C i j 2
  have hh : (C (1 / 2) : R) * 2 = 1 := by
    simpa only [map_mul, map_one, map_ofNat] using congrArg (C : ℝ →+* R) (show (1 / 2 : ℝ) * 2 = 1 by norm_num)
  simp only [vort, stream, Derivation.leibniz, Derivation.leibniz_pow,
    map_add, map_sub, map_neg, map_zero, Nat.cast_ofNat, h2, gen_C, gen01_0, gen01_1, gen01_2, gen02_0, gen02_1,
    gen02_2, gen12_0, gen12_1, gen12_2, smul_eq_mul, smul_zero, mul_zero,
    add_zero, zero_add, sub_zero, nsmul_eq_mul, Nat.reduceSub, pow_one]
  simp only [map_mul, map_ofNat]
  generalize (C (1 / 2) : R) = a at hh ⊢
  linear_combination (2 * C ω * a * C s * (X 0 ^ 2 + X 1 ^ 2 + X 2 ^ 2) - 2 * C ω * X 2) * hh

theorem stationary (ω s : ℝ) : transport (stream ω s) (vort ω (stream ω s)) = 0 := by
  rw [scalar_identity]
  have h6 (i : Fin 3) : (pderiv i : R → R) 6 = 0 := by
    simpa only [map_ofNat] using (show pderiv i (C (6 : ℝ)) = 0 from pderiv_C)
  simp [transport, velocity, gen_apply, Derivation.leibniz, smul_eq_mul, h6]
  ring

theorem stream_value (ω s : ℝ) (x : Sphere) :
    value (stream ω s) x = -ω / 2 * (x.val 2 + s * harmonic special x) := by
  simp only [stream, value, map_neg, map_mul, map_add, map_pow, map_sub, eval_C, eval_X, harmonic, special]
  linear_combination ω * s / 4 * (on_sphere x)

theorem vort_value (ω s : ℝ) :
    value (vort ω (stream ω s)) = wave (3 * ω) (special.smul (s * (3 * ω))) := by
  funext x
  rw [scalar_identity]
  have h : value (-6 * stream ω s) x = -6 * value (stream ω s) x := by simp [value]
  rw [h, stream_value]
  simp only [wave, Coeffs.smul, harmonic]
  ring

theorem antipodal_velocity (ω : ℝ) (x : Sphere) (i : Fin 3) :
    value (velocity (stream ω (-1)) i) x =
      -value (velocity (stream ω 1) i) (move antipode x) := by
  fin_cases i <;>
    simp [velocity, stream, value, Derivation.leibniz, Derivation.leibniz_pow,
      gen01_0, gen01_1, gen01_2, gen02_0, gen02_1, gen02_2, gen12_0, gen12_1, gen12_2,
      smul_eq_mul, nsmul_eq_mul, antipode_coord] <;> ring

theorem energy_eq (ω : ℝ) : energy (stream ω 1) = energy (stream ω (-1)) := by
  unfold energy
  apply congrArg (fun a : ℝ => a / 2)
  refine (integral_move antipode (value_continuous (Gam (stream ω 1) (stream ω 1)))).symm.trans ?_
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro x
  have h (P : R) (y : Sphere) : value (Gam P P) y = value (velocity P 0) y ^ 2 +
      value (velocity P 1) y ^ 2 + value (velocity P 2) y ^ 2 := by
    simp [Gam, value, velocity]
    ring
  dsimp only
  rw [h, h, antipodal_velocity, antipodal_velocity, antipodal_velocity]
  ring

theorem modes_eq (ω : ℝ) (i : Fin 3) :
    mode (vort ω (stream ω 1)) i = mode (vort ω (stream ω (-1))) i := by
  unfold mode
  refine (integral_move antipode (f := fun x => x.val i * value (vort ω (stream ω 1)) x)
    ((coord_continuous i).mul (value_continuous (vort ω (stream ω 1))))).symm.trans ?_
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro x
  simp only [vort_value, wave, Coeffs.smul, harmonic, antipode_coord]
  ring

theorem identical_laws (ω : ℝ) : area.map (value (vort ω (stream ω 1))) =
    area.map (value (vort ω (stream ω (-1)))) := by
  simp only [vort_value, one_mul, neg_one_mul]
  have h := special_rearrangement (3 * ω)
  have hf := (wave_continuous (3 * ω) (special.smul (3 * ω))).measurable
  have hg := (wave_continuous (3 * ω) (special.smul (-(3 * ω)))).measurable
  apply Measure.ext_of_Iic
  intro a
  rw [← Set.compl_Ioi, measure_compl measurableSet_Ioi (measure_ne_top _ _),
    measure_compl measurableSet_Ioi (measure_ne_top _ _),
    Measure.map_apply hf measurableSet_Ioi, Measure.map_apply hg measurableSet_Ioi,
    Measure.map_apply hf MeasurableSet.univ, Measure.map_apply hg MeasurableSet.univ]
  exact congrArg₂ _ rfl (h a)

theorem casimirs (ω : ℝ) (Φ : ℝ → ℝ) (hΦ : Measurable Φ) :
    (∫ x, Φ (value (vort ω (stream ω 1)) x) ∂area) =
    ∫ x, Φ (value (vort ω (stream ω (-1))) x) ∂area := by
  rw [← integral_map (value_continuous (vort ω (stream ω 1))).measurable.aemeasurable
    hΦ.aestronglyMeasurable, identical_laws, integral_map
    (value_continuous (vort ω (stream ω (-1)))).measurable.aemeasurable hΦ.aestronglyMeasurable]

theorem scalar_separation {ω : ℝ} (hω : ω ≠ 0) (L : Space ≃ₗᵢ[ℝ] Space) :
    (¬ ∀ x, value (vort ω (stream ω (-1))) x = value (vort ω (stream ω 1)) (move L x)) ∧
    (¬ ∀ x, value (stream ω (-1)) x = value (stream ω 1) (move L x)) := by
  have hv : ¬ ∀ x, value (vort ω (stream ω (-1))) x = value (vort ω (stream ω 1)) (move L x) := by
    simp only [vort_value, neg_one_mul, one_mul]
    exact special_not_congruent (mul_ne_zero (by norm_num) hω) L
  refine ⟨hv, fun h => hv fun x => ?_⟩
  rw [scalar_identity, scalar_identity]
  simpa [value, h x] using congrArg (fun a : ℝ => -6 * a) (h x)

end Steady
end EulerSphere
