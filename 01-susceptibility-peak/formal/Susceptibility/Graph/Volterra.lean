module

public import Susceptibility.Graph.LeftTail

/-!
A uniqueness criterion for the third moment. The unknown function is
the error in a primitive. Its derivative is an integral over its past.
On a sufficiently negative half-line a quadratic decay bound improves
geometrically. An exponential barrier then propagates zero to any endpoint.
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
namespace Susceptibility.Graph.Volterra

def defect (z : ℝ) := moment 1 z / 2 - z * profile z - 1

structure Equation (g : ℝ → ℝ) : Prop where
  slope : ∀ z, HasDerivAt g (defect z) z
  past : ∀ z, defect z = ∫ x in Ioi (0:ℝ), g (z-x) * integrand z x
  decay : ∃ K : ℝ, 0 ≤ K ∧ ∀ r ≥ 1, |g (-r)| ≤ K/r^2

theorem increments {a b : ℝ} (hab : a ≤ b) {g f p q : ℝ → ℝ}
    (hg : ∀ x ∈ Icc a b, HasDerivAt g (p x) x)
    (hf : ∀ x ∈ Icc a b, HasDerivAt f (q x) x)
    (hd : ∀ x ∈ Icc a b, |p x| ≤ q x) :
    |g b - g a| ≤ f b - f a := by
  have H (F Q : ℝ → ℝ) (h : ∀ x ∈ Icc a b, HasDerivAt F (Q x) x)
      (hp : ∀ x ∈ Icc a b, 0 ≤ Q x) : F a ≤ F b := by
    have hm : MonotoneOn F (Icc a b) := monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun x hx => (h x hx).continuousAt.continuousWithinAt)
      (fun x hx => (h x (interior_subset hx)).differentiableAt.differentiableWithinAt)
      (fun x hx => (h x (interior_subset hx)).deriv.symm ▸ hp x (interior_subset hx))
    exact hm (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab
  have h1 := H (fun x => f x + g x) (fun x => q x + p x)
    (fun x hx => (hf x hx).fun_add (hg x hx)) fun x hx => by linarith [(abs_le.mp (hd x hx)).1]
  have h2 := H (fun x => f x - g x) (fun x => q x - p x)
    (fun x hx => (hf x hx).fun_sub (hg x hx)) fun x hx => by linarith [(abs_le.mp (hd x hx)).2]
  rw [abs_le]
  constructor <;> linarith

variable {g : ℝ → ℝ}

theorem Equation.bound (h : Equation g) {z C : ℝ} (hc : ∀ w < z, |g w| ≤ C) :
    |defect z| ≤ C * profile z := by
  rw [h.past, ← Real.norm_eq_abs, profile, ← integral_const_mul]
  apply norm_integral_le_of_norm_le ((integrand_integrable z).const_mul C)
  filter_upwards [ae_restrict_mem (measurableSet_Ioi (a := (0:ℝ)))] with x hx
  have hi := integrand_pos convergence z hx
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos hi]
  exact mul_le_mul_of_nonneg_right (hc _ (sub_lt_self _ hx)) hi.le

def Tail (g : ℝ → ℝ) (R K : ℝ) := ∀ r ≥ R, |g (-r)| ≤ K/r^2

theorem Equation.tail_bound (h : Equation g) {R K : ℝ}
    (hR : 1 ≤ R) (hk : 0 ≤ K) (hK : Tail g R K) {r : ℝ} (hr : R ≤ r) :
    |defect (-r)| ≤ (K/r^2) * profile (-r) := by
  apply h.bound
  intro w hw
  have hw' : r ≤ -w := by linarith
  have hr' : 0 < r := by linarith
  have H := hK (-w) (hr.trans hw')
  rw [neg_neg] at H
  exact H.trans (div_le_div_of_nonneg_left hk (by positivity)
    (pow_le_pow_left₀ hr'.le hw' 2))

theorem Equation.profile_bound (h : Equation g) {R K : ℝ}
    (hR : 1 ≤ R) (hk : 0 ≤ K) (hRk : 4*K ≤ R) (hK : Tail g R K)
    {r : ℝ} (hr : R ≤ r) : r * profile (-r) ≤ 4/3 := by
  have h1 := (abs_le.mp (h.tail_bound hR hk hK hr)).2
  have h2 : K/r^2 ≤ r/4 := by
    refine (div_le_self hk (one_le_pow₀ (hR.trans hr))).trans ?_
    linarith
  unfold defect at h1
  linarith [mul_le_mul_of_nonneg_right h2 (profile_positive (-r)).le, moment_positive 1 (-r)]

theorem Equation.tail_step (h : Equation g) {R K : ℝ}
    (hR : 1 ≤ R) (hk : 0 ≤ K) (hRk : 4*K ≤ R) (hK : Tail g R K) :
    Tail g R (2/3*K) := by
  intro r hr
  have hr' : 0 < r := by linarith
  have limit := (tendsto_pow_atTop (α := ℝ) (by decide : 2 ≠ 0)).const_div_atTop K
  have H : ∀ s ≥ r, |g (-r)| ≤ K/s^2 + (2/3*K)/r^2 := by
    intro s hs
    have H := increments (g := fun x => g (-x)) (p := fun x => -defect (-x))
      (f := fun x => -(2/3*K)/x^2) (q := fun x => 4/3*K/x^3) hs
      (fun x _ => by simpa [Function.comp_def] using (h.slope (-x)).comp x (hasDerivAt_id' x).neg)
      (fun x hx => by
        have hx' := hr'.trans_le hx.1
        convert (hasDerivAt_const x (-(2/3*K))).div (hasDerivAt_pow 2 x) (by positivity) using 1
        norm_num
        field_simp
        ring)
      (fun x hx => by
        have hx' := hr'.trans_le hx.1
        rw [abs_neg]
        refine (h.tail_bound hR hk hK (hr.trans hx.1)).trans ?_
        have hu := h.profile_bound hR hk hRk hK (hr.trans hx.1)
        field_simp
        nlinarith)
    have h0 : 0 ≤ 2/3*K/s^2 := by positivity
    rw [abs_sub_comm, neg_div, neg_div] at H
    linarith [hK s (hr.trans hs), abs_sub_abs_le_abs_sub (g (-r)) (g (-s))]
  exact le_of_tendsto_of_tendsto (tendsto_const_nhds)
    (by simpa using limit.add_const (2/3*K/r^2)) ((eventually_ge_atTop r).mono H)

theorem Equation.left (h : Equation g) : ∃ a, ∀ z ≤ a, g z = 0 := by
  obtain ⟨K,hk,hK⟩ := h.decay
  let R := max 1 (4*K)
  have hR : 1 ≤ R := le_max_left _ _
  have hRk : 4*K ≤ R := le_max_right _ _
  have hs : ∀ n : ℕ, Tail g R ((2/3)^n*K) := by
    intro n
    induction n with
    | zero =>
      rw [pow_zero, one_mul]
      exact fun _ hr => hK _ (hR.trans hr)
    | succ n ih =>
      rw [pow_succ', mul_assoc]
      have hle : (2/3:ℝ)^n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      exact h.tail_step hR (by positivity)
        ((mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hk hle) (by norm_num)).trans hRk) ih
  refine ⟨-R, fun z hz => ?_⟩
  have H := ((tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 2/3) (by norm_num)).mul_const K).div_const ((-z)^2)
  rw [zero_mul, zero_div] at H
  have h0 : |g z| ≤ 0 := ge_of_tendsto H (Eventually.of_forall fun n => by
    simpa using hs n (-z) (by linarith))
  exact abs_nonpos_iff.mp h0

def Envelope (g : ℝ → ℝ) (a b M C : ℝ) :=
  ∀ z ∈ Icc a b, |g z| ≤ C * Real.exp (2*M*z)

theorem Equation.step (h : Equation g) {a b M C : ℝ}
    (ha : ∀ z ≤ a, g z = 0) (hm : 0 ≤ M) (hM : ∀ z ∈ Icc a b, profile z ≤ M)
    (hc : 0 ≤ C) (hC : Envelope g a b M C) : Envelope g a b M (C/2) := by
  intro z hz
  have H := increments (f := fun t => C/2 * Real.exp (2*M*t))
    (q := fun t => C * Real.exp (2*M*t) * M) hz.1 (fun t _ => h.slope t)
    (fun t _ => by
      convert (((hasDerivAt_id' t).const_mul (2*M)).exp.const_mul (C/2)) using 1
      ring)
    (fun t ht => by
      have hh : ∀ w < t, |g w| ≤ C * Real.exp (2*M*t) := by
        intro w hw
        by_cases hwa : w ≤ a
        · rw [ha w hwa, abs_zero]; positivity
        exact (hC w ⟨by linarith, hw.le.trans (ht.2.trans hz.2)⟩).trans
          (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
            (mul_le_mul_of_nonneg_left hw.le (by positivity))) hc)
      exact (h.bound hh).trans (mul_le_mul_of_nonneg_left
        (hM t ⟨ht.1,ht.2.trans hz.2⟩) (by positivity)))
  rw [ha a le_rfl, sub_zero] at H
  exact H.trans (sub_le_self _ (by positivity))

theorem Equation.zero (h : Equation g) (b : ℝ) : g b = 0 := by
  obtain ⟨a,ha⟩ := h.left
  by_cases hb : b ≤ a
  · exact ha _ hb
  have hb' : a ≤ b := by linarith
  have hg : Continuous g := continuous_iff_continuousAt.mpr fun z => (h.slope z).continuousAt
  have hp : Continuous profile := by rw [profile_eq_moment]; exact (moment_diff _).continuous
  obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc a b) hp.continuousOn
  have hM' (z : ℝ) (hz : z ∈ Icc a b) : profile z ≤ M :=
    (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using hM z hz)
  have hm := (profile_positive b).le.trans (hM' b (right_mem_Icc.mpr hb'))
  have H : Continuous (fun z => g z / Real.exp (2*M*z)) := by
    exact hg.div (by fun_prop) (fun _ => (Real.exp_pos _).ne')
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc a b) H.continuousOn
  have hc := (norm_nonneg _).trans (hC b (right_mem_Icc.mpr hb'))
  have Hn : ∀ n : ℕ, Envelope g a b M ((1/2)^n*C) := by
    intro n
    induction n with
    | zero =>
      rw [pow_zero, one_mul]
      intro z hz
      have h' := hC z hz
      rw [Real.norm_eq_abs, abs_div, abs_of_pos (Real.exp_pos _), div_le_iff₀ (Real.exp_pos _)]
        at h'
      exact h'
    | succ n ih =>
      rw [pow_succ', show 1/2*((1/2:ℝ)^n)*C = ((1/2)^n*C)/2 by ring]
      exact h.step ha hm hM' (by positivity) ih
  have hlim := ((tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).mul_const C).mul_const (Real.exp (2*M*b))
  rw [zero_mul, zero_mul] at hlim
  exact abs_nonpos_iff.mp (ge_of_tendsto hlim
    (Eventually.of_forall fun n => Hn n b (right_mem_Icc.mpr hb')))

theorem Equation.third (h : Equation g) : ThirdMoment := by
  intro z
  have H := h.past z
  simp only [h.zero, zero_mul, integral_zero] at H
  unfold defect at H
  linarith

end Susceptibility.Graph.Volterra
