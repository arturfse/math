module

public import Susceptibility.Graph.Primitive

/-!
Quadratic decay of the error in the primitive. Set y = r² x and a = r⁻³.
The constant term of the companion series cancels a gamma integral.
The other terms admit an integrable bound independent of r ≥ 1.
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
namespace Susceptibility.Graph.Volterra

def penalty (a y : ℝ) := a*y^2/2+a^2*y^3/6
def gap (a y t : ℝ) :=
  1 + (1+a*y)^2 * companion t * Real.exp (-penalty a y) / 2

theorem penalty_bounds {a y : ℝ} (ha : a ∈ Icc (0:ℝ) 1) (hy : 0 ≤ y) :
    0 ≤ penalty a y ∧ penalty a y ≤ a*(1+y)^5 := by
  have ha0 := ha.1
  have ha1 := ha.2
  have h : a^2 ≤ a := by nlinarith
  unfold penalty
  refine ⟨by positivity, ?_⟩
  have hp : y^2/2 + y^3/6 ≤ (1+y)^3 := by nlinarith [pow_nonneg hy 3]
  have hq : (1+y)^3 ≤ (1+y)^5 := pow_le_pow_right₀ (by linarith) (by decide)
  linarith [mul_le_mul_of_nonneg_left (hp.trans hq) ha0,
    mul_le_mul_of_nonneg_right h (pow_nonneg hy 3)]

theorem square_bounds {a y : ℝ} (ha : a ∈ Icc (0:ℝ) 1) (hy : 0 ≤ y) :
    1 ≤ (1+a*y)^2 ∧ (1+a*y)^2 ≤ (1+y)^2 ∧ (1+a*y)^2-1 ≤ a*(1+y)^5 := by
  have h0 := mul_nonneg ha.1 hy
  have h1 := mul_le_of_le_one_left hy ha.2
  have hp : (1+a*y)^2 ≤ (1+y)^2 := by nlinarith
  have hq : (1+y)^2 ≤ (1+y)^5 := pow_le_pow_right₀ (by linarith) (by decide)
  refine ⟨by nlinarith, hp, ?_⟩
  linarith [mul_le_mul_of_nonneg_left hq ha.1, ha.1,
    mul_le_mul_of_nonneg_left h1 h0]

theorem companion_penalty {a y t : ℝ} (ha : a ∈ Icc (0:ℝ) 1) (hy : 0 ≤ y)
    (ht : 0 ≤ t) (he : t^2 = a^2*y^3) :
    (companion t + 2)*Real.exp (-penalty a y) ∈ Icc (0:ℝ) (2*a*(1+y)^3) := by
  obtain ⟨hl,hu⟩ := companion_tail ht
  have ha0 := ha.1
  have ha1 := ha.2
  have hn : exponent t ≤ penalty a y := by
    unfold exponent penalty
    rw [mul_pow, he]
    nlinarith [mul_nonneg ha0 (sq_nonneg y), mul_nonneg (sq_nonneg a) (pow_nonneg hy 3)]
  have hs : Real.sqrt Real.pi/2 ≤ 1 := by
    have := Real.pi_lt_four
    nlinarith [Real.sq_sqrt Real.pi_pos.le]
  have hy3 : 1+y^3 ≤ (1+y)^3 := by nlinarith
  have h2 : t^2 ≤ a*(1+y)^3 := by
    rw [he]
    exact mul_le_mul (by nlinarith) (by linarith) (by positivity) ha0
  have h1 : t ≤ a*(1+y)^3 := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [he, mul_pow]
    exact mul_le_mul_of_nonneg_left (by nlinarith [pow_nonneg hy 3]) (sq_nonneg a)
  have hm : multiplier t 0 + multiplier t 1 ≤ 2*a*(1+y)^3 := by
    simp only [multiplier, pow_zero, pow_one]
    linarith [mul_le_mul_of_nonneg_right hs ht, mul_le_mul_of_nonneg_right hs (sq_nonneg t)]
  refine ⟨mul_nonneg hl (Real.exp_pos _).le, ?_⟩
  have hi := psi_upper ht
  have h : companion t + 2 ≤ 2*a*(1+y)^3 * Real.exp (exponent t) := by
    linarith [mul_le_mul_of_nonneg_right hm (Real.exp_pos (exponent t)).le]
  refine (mul_le_mul_of_nonneg_right h (Real.exp_pos _).le).trans ?_
  rw [mul_assoc, ← Real.exp_add]
  exact mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr (by linarith))

theorem gap_bound {a y t : ℝ} (ha : a ∈ Icc (0:ℝ) 1) (hy : 0 ≤ y)
    (ht : 0 ≤ t) (he : t^2 = a^2*y^3) :
    |gap a y t| ≤ 2*a*(1+y)^5 := by
  obtain ⟨hl,hu⟩ := companion_penalty ha hy ht he
  obtain ⟨h0,h1,h2⟩ := square_bounds ha hy
  obtain ⟨hp,hq⟩ := penalty_bounds ha hy
  have ha0 := ha.1
  have hex := Real.exp_pos (-penalty a y)
  have he1 : Real.exp (-penalty a y) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by linarith)
  have he2 := Real.add_one_le_exp (-penalty a y)
  have hs := mul_le_mul h1 hu hl (sq_nonneg _)
  have hs0 := mul_nonneg (sq_nonneg (1+a*y)) hl
  have hh := mul_le_mul_of_nonneg_right h0 hex.le
  have hh' := mul_le_mul_of_nonneg_left he1 (sq_nonneg (1+a*y))
  unfold gap
  rw [abs_le]
  constructor
  · linarith [mul_nonneg ha0 (pow_nonneg (show 0 ≤ 1+y by positivity) 5)]
  · linarith

def baseDensity (y : ℝ) :=
  y^(-(1/2:ℝ)) * Real.exp (-(y/2)) / Real.sqrt (2*Real.pi)

theorem base_integrable (n : ℕ) :
    IntegrableOn (fun y => y^n * baseDensity y) (Ioi 0) := by
  have hp : (0:ℝ) < 1/2+n := by positivity
  refine IntegrableOn.congr_fun (gammaTerm_integrable zero_lt_one hp) ?_ measurableSet_Ioi
  intro y hy
  dsimp only
  rw [GammaTerm, baseDensity, show (1/2:ℝ)+n-1 = -(1/2)+(n:ℝ) by ring,
    Real.rpow_add (show 0 < y from hy), Real.rpow_natCast, one_pow, one_pow,
    show (1:ℝ)/2*y = y/2 by ring]
  ring

def envelope (y : ℝ) := 2 * (1+y)^5 * baseDensity y

theorem envelope_integrable : IntegrableOn envelope (Ioi 0) := by
  unfold envelope IntegrableOn
  simpa only [pow_zero, one_mul, ← mul_assoc] using
    (powers base_integrable 1 5 0).const_mul (2:ℝ)

def shifted (r x : ℝ) :=
  density (-r) x + (1/r^3)*GammaTerm r (1/2) x

theorem shifted_value {r : ℝ} (hr : 0 < r) :
    (∫ x in Ioi (0:ℝ), shifted r x) = difference (-r) := by
  have hi := gammaTerm_integrable hr (by norm_num : (0:ℝ) < 1/2)
  unfold shifted
  rw [integral_add (density_integrable _) (hi.const_mul _), integral_const_mul,
    gammaTerm_integral hr (by norm_num), gamma_half hr, difference, V]
  field_simp
  ring

theorem shifted_eq {r y : ℝ} (hr : 0 < r) (hy : 0 < y) :
    shifted r ((r^2)⁻¹*y) = r^3 * baseDensity y *
      gap (1/r^3) y (((r^2)⁻¹*y)^(3/2:ℝ)) := by
  have hp : ((r^2)⁻¹*y)^(-(1/2:ℝ)) = r*y^(-(1/2:ℝ)) := by
    rw [Real.rpow_neg (by positivity), Real.rpow_neg hy.le,
      ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, Real.sqrt_mul (by positivity),
      Real.sqrt_inv, Real.sqrt_sq hr.le, mul_inv, inv_inv]
  have he : E (-r) ((r^2)⁻¹*y) =
      Real.exp (-(y/2)) * Real.exp (-penalty (1/r^3) y) := by
    rw [E, ← Real.exp_add]
    congr 1
    unfold kernel penalty
    field_simp
    ring
  have hq : rate (-r) ((r^2)⁻¹*y) = r^2*(1+1/r^3*y)^2/2 := by
    unfold rate
    field_simp
    ring
  rw [shifted, density, hq, U, C, he, GammaTerm,
    show (1/2:ℝ)-1 = -(1/2) by ring, hp,
    show r^2/2 * ((r^2)⁻¹*y) = y/2 by field_simp, baseDensity, gap]
  field_simp
  ring

theorem shifted_bound {r y : ℝ} (hr : 1 ≤ r) (hy : 0 < y) :
    ‖shifted r ((r^2)⁻¹*y)‖ ≤ envelope y := by
  have hp := zero_lt_one.trans_le hr
  have ha : 1/r^3 ∈ Icc (0:ℝ) 1 :=
    ⟨by positivity, one_div_le_one_div_of_le zero_lt_one (one_le_pow₀ hr) |>.trans
      (by norm_num)⟩
  have ht := Real.rpow_nonneg (show 0 ≤ (r^2)⁻¹*y by positivity) (3/2:ℝ)
  have he : (((r^2)⁻¹*y)^(3/2:ℝ))^2 = (1/r^3)^2*y^3 := by
    rw [← Real.rpow_mul_natCast (by positivity)]
    norm_num
    field_simp
  have hb : 0 ≤ baseDensity y := by unfold baseDensity; positivity
  rw [Real.norm_eq_abs, shifted_eq hp hy, abs_mul,
    abs_of_nonneg (mul_nonneg (pow_nonneg hp.le 3) hb)]
  refine (mul_le_mul_of_nonneg_left (gap_bound ha hy.le ht he) (by positivity)).trans_eq ?_
  unfold envelope
  field_simp

theorem difference_decay :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ r ≥ 1, |difference (-r)| ≤ K/r^2 := by
  let K := ∫ y in Ioi (0:ℝ), envelope y
  refine ⟨|K|, abs_nonneg _, fun r hr => ?_⟩
  have hp := zero_lt_one.trans_le hr
  have h := integral_comp_mul_left_Ioi' (shifted r) 0 (inv_pos.mpr (pow_pos hp 2))
  rw [mul_zero, smul_eq_mul, shifted_value hp] at h
  have he : ‖∫ y in Ioi (0:ℝ), shifted r ((r^2)⁻¹*y)‖ ≤ K := by
    refine norm_integral_le_of_norm_le envelope_integrable ?_
    filter_upwards [ae_restrict_mem (measurableSet_Ioi (a := (0:ℝ)))] with y hy
    exact shifted_bound hr hy
  rw [← h, abs_mul, abs_of_pos (by positivity : 0 < (r^2)⁻¹), div_eq_mul_inv, mul_comm |K|]
  rw [Real.norm_eq_abs] at he
  exact mul_le_mul_of_nonneg_left (he.trans (le_abs_self K)) (by positivity)

end Susceptibility.Graph.Volterra
