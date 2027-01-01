module

public import Susceptibility.Graph.Seeds

/-!
Directed rounding for the unit interval moments. After certifying all
six seeds we use the *forward* recurrence for M. Only the last few steps
can amplify rounding errors.
-/

@[expose] public section
noncomputable section
open Set MeasureTheory
namespace Susceptibility.Graph.Seeds

def down (a b : ℕ) := (a-b)/4096

def m (s : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) (start (s%6))
    (fun i a => down ((s%6+6*i+1)*a) (e+2)) (s/6)

theorem m_start {s : ℕ} (h : s < 6) : m s = start s := by
  rw [m, Nat.mod_eq_of_lt h, Nat.div_eq_of_lt h]
  rfl

theorem m_step (s : ℕ) : m (s+6) = down ((s+1)*m s) (e+2) := by
  rw [m, Nat.add_mod_right, Nat.add_div_right _ (by decide : 0 < 6)]
  change down ((s%6 + 6*(s/6) + 1)*m s) _ = _
  rw [Nat.mod_add_div]

theorem down_lo {a b : ℕ} {x : ℝ} (hx : 0 ≤ x) (h : (a:ℝ) ≤ 4096*x+b) :
    (down a b:ℝ) ≤ x := by
  by_cases hab : b ≤ a
  · have H : (down a b:ℝ) * 4096 ≤ ↑(a-b) := by exact_mod_cast Nat.div_mul_le_self (a-b) 4096
    rw [Nat.cast_sub hab] at H
    linarith
  · simpa [down, Nat.sub_eq_zero_of_le (le_of_not_ge hab)] using hx

theorem down_hi (a b : ℕ) : (a:ℝ) ≤ 4096*(down a b:ℝ) + b + 4096 := by
  have H := Nat.mod_add_div (a-b) 4096
  have H' := Nat.mod_lt (a-b) (by decide : 0 < 4096)
  have h : a ≤ 4096*down a b + b + 4096 := by unfold down; omega
  exact_mod_cast h

def budget (s : ℕ) : ℝ := ((s:ℝ)+2) * 2^(s/6 - 680)

theorem budget_step (s : ℕ) (hs : s+6 ≤ 4236) :
    ((s:ℝ)+1)*budget s + 4098 ≤ 4096*budget (s+6) := by
  unfold budget
  rw [Nat.add_div_right _ (by decide : 0 < 6)]
  push_cast
  by_cases h : s/6 < 680
  · rw [show s/6-680 = 0 by omega, show s/6-679 = 0 by omega, pow_zero]
    have h' : (s:ℝ) ≤ 4095 := by exact_mod_cast (show s ≤ 4095 by omega)
    nlinarith
  · rw [show s/6-679 = s/6-680+1 by omega, pow_succ]
    have h' : (s:ℝ)+1 ≤ 8192 := by exact_mod_cast (show s+1 ≤ 8192 by omega)
    have h1 : (1:ℝ) ≤ 2^(s/6-680) := one_le_pow₀ (by norm_num)
    linarith [mul_le_mul_of_nonneg_right h'
      (show 0 ≤ ((s:ℝ)+2)*2^(s/6-680) by positivity)]

theorem m_bound (s : ℕ) (hs : s ≤ 4236) :
    (scale:ℝ)*M s ∈ Icc (m s:ℝ) (m s+budget s) := by
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    by_cases h : s < 6
    · rw [m_start h]
      have hB : 2 ≤ budget s := by
        rw [budget, Nat.div_eq_of_lt h, Nat.zero_sub, pow_zero]
        linarith
      exact ⟨(M_seed s h).1, (M_seed s h).2.trans (add_le_add_right hB _)⟩
    obtain ⟨r,rfl⟩ : ∃ r, s = r+6 := ⟨s-6, by omega⟩
    obtain ⟨hl,hu⟩ := ih r (by omega) (by omega)
    have he := congrArg ((scale:ℝ) * ·) (M_step r)
    obtain ⟨hel,heu⟩ := E_seed
    rw [m_step]
    constructor
    · apply down_lo (mul_nonneg (by positivity) (M_nonneg _))
      push_cast
      linarith [mul_le_mul_of_nonneg_left hl (show 0 ≤ (r:ℝ)+1 by positivity)]
    · have hD := down_hi ((r+1)*m r) (e+2)
      push_cast at hD
      linarith [mul_le_mul_of_nonneg_left hu (show 0 ≤ (r:ℝ)+1 by positivity), budget_step r hs]

theorem m_accuracy (s : ℕ) (hs : s ≤ 4236) :
    (scale:ℝ)*M s ∈ Icc (m s:ℝ) (m s+2^40) := by
  have hb : budget s ≤ 2^40 := by
    have hu : (s:ℝ) ≤ 4236 := by exact_mod_cast hs
    exact (mul_le_mul (show (s:ℝ)+2 ≤ 2^14 by linarith)
      (pow_le_pow_right₀ (show (1:ℝ) ≤ 2 by norm_num) (show s/6-680 ≤ 26 by omega))
      (by positivity) (by positivity)).trans (by norm_num)
  exact ⟨(m_bound s hs).1, (m_bound s hs).2.trans (add_le_add_right hb _)⟩

theorem M_le (s : ℕ) : M s ≤ 1 := by
  have hi : IntegrableOn (fun _ : ℝ => (1:ℝ)) (Ioc 0 1) :=
    continuous_const.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have h : ∀ u ∈ Ioc (0:ℝ) 1, unitKernel s u ≤ 1 := by
    intro u hu
    exact (mul_le_of_le_one_right (pow_nonneg hu.1.le _)
      (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
        (by norm_num [alpha]) (pow_nonneg hu.1.le 6)))).trans
      (pow_le_one₀ hu.1.le hu.2)
  exact (setIntegral_mono_on (unitKernel_integrable s) hi measurableSet_Ioc h).trans_eq
    (by simp)

theorem m_le (s : ℕ) (hs : s ≤ 4236) : m s ≤ scale := by
  exact_mod_cast (m_bound s hs).1.trans (mul_le_of_le_one_right (by positivity) (M_le s))

end Susceptibility.Graph.Seeds
