module

public import AC.Spin

@[expose] public section

/-!
# Eigenvectors of `n · J` from products of linear forms
-/

namespace AC
open Matrix Polynomial ComplexConjugate

variable {N : ℕ}

lemma coeff_X_mul_derivative (f : ℂ[X]) (n : ℕ) : (X * derivative f).coeff n = n * f.coeff n := by
  cases n with
  | zero => simp
  | succ n => rw [coeff_X_mul, coeff_derivative]; push_cast; ring

lemma mul_derivative_pow (u : ℂ[X]) (a : ℕ) :
    u * derivative (u ^ a) = C (a : ℂ) * u ^ a * derivative u := by
  cases a with
  | zero => simp
  | succ a => rw [derivative_pow_succ, pow_succ]; simp only [map_add, map_natCast, map_one]; push_cast; ring

/-- The product `(α X + β)^a (ᾱ - β̄ X)^b`. -/
noncomputable def frm (α β : ℂ) (a b : ℕ) : ℂ[X] :=
  (C α * X + C β) ^ a * (C (conj α) - C (conj β) * X) ^ b

lemma frm_natDegree_le (α β : ℂ) (a b : ℕ) : (frm α β a b).natDegree ≤ a + b := by
  unfold frm
  refine natDegree_mul_le.trans (Nat.add_le_add ?_ ?_)
  · refine natDegree_pow_le.trans ?_
    have : (C α * X + C β).natDegree ≤ 1 := natDegree_linear_le
    nlinarith
  · refine natDegree_pow_le.trans ?_
    have : (C (conj α) - C (conj β) * X).natDegree ≤ 1 := by
      have e : C (conj α) - C (conj β) * X = C (-conj β) * X + C (conj α) := by
        rw [map_neg]; ring
      rw [e]; exact natDegree_linear_le
    nlinarith

lemma frm_ne_zero {α β : ℂ} (h : α * conj α + β * conj β = 1) (a b : ℕ) : frm α β a b ≠ 0 := by
  unfold frm
  refine mul_ne_zero (pow_ne_zero _ fun h0 => ?_) (pow_ne_zero _ fun h0 => ?_)
  · have h1 := congrArg (fun q : ℂ[X] => q.coeff 1) h0
    have h2 := congrArg (fun q : ℂ[X] => q.coeff 0) h0
    simp at h1 h2
    rw [h1, h2] at h; simp at h
  · have h1 := congrArg (fun q : ℂ[X] => q.coeff 1) h0
    have h2 := congrArg (fun q : ℂ[X] => q.coeff 0) h0
    simp at h1 h2
    rw [h1, h2] at h; simp at h

/-- The first order differential equation satisfied by `frm`. -/
lemma frm_ode {α β : ℂ} (h : α * conj α + β * conj β = 1) (a b : ℕ) :
    (C α * X + C β) * ((C (conj α) - C (conj β) * X) * derivative (frm α β a b)
      + C (conj β * (a + b)) * frm α β a b) = C (a : ℂ) * frm α β a b := by
  set u : ℂ[X] := C α * X + C β with hu
  set w : ℂ[X] := C (conj α) - C (conj β) * X with hw
  have du : derivative u = C α := by simp [hu]
  have dw : derivative w = - C (conj β) := by simp [hw]
  have h1 := mul_derivative_pow u a
  have h2 := mul_derivative_pow w b
  rw [du] at h1; rw [dw] at h2
  have huw : C α * w + C (conj β) * u = 1 := by
    rw [hu, hw]
    have : (1 : ℂ[X]) = C (α * conj α + β * conj β) := by rw [h]; simp
    rw [this]; simp only [map_add, map_mul]; ring
  have e : derivative (frm α β a b) = derivative (u ^ a) * w ^ b + u ^ a * derivative (w ^ b) := by
    rw [frm, derivative_mul]
  rw [e, show frm α β a b = u ^ a * w ^ b from rfl]
  simp only [map_mul, map_add, map_natCast]
  simp only [map_natCast] at h1 h2
  linear_combination (w * w ^ b) * h1 + (u * u ^ a) * h2 + ((a : ℂ[X]) * u ^ a * w ^ b) * huw

/-- The coefficients of `frm` are an eigenvector of `n · J` in the ladder form. -/
lemma stp_frm {α β : ℂ} (h : α * conj α + β * conj β = 1) {a b : ℕ} (hab : a + b = N) (i : ℕ) :
    stp N (α * conj β) (conj α * β) (α * conj α - β * conj β) (frm α β a b).coeff i
      = ((a : ℂ) - (N : ℂ) / 2) * (frm α β a b).coeff i := by
  have hN : (a : ℂ) + b = N := by exact_mod_cast hab
  set f := frm α β a b with hf
  have ode := frm_ode h a b
  rw [← hf, hN] at ode
  have e : (C α * X + C β) * ((C (conj α) - C (conj β) * X) * derivative f + C (conj β * N) * f)
      = C (β * conj α) * derivative f + C (α * conj α - β * conj β) * (X * derivative f)
        - C (α * conj β) * (X * (X * derivative f)) + C (α * conj β * N) * (X * f)
        + C (β * conj β * N) * f := by
    simp only [map_mul, map_sub]; ring
  rw [e] at ode
  have hc := congrArg (fun q : ℂ[X] => q.coeff i) ode
  simp only [coeff_add, coeff_sub, coeff_C_mul] at hc
  cases i with
  | zero =>
    simp only [coeff_X_mul_zero, coeff_derivative] at hc
    simp only [stp]
    push_cast at hc ⊢
    linear_combination hc - (N : ℂ) / 2 * f.coeff 0 * h
  | succ i =>
    simp only [coeff_X_mul, coeff_X_mul_derivative, coeff_derivative] at hc
    simp only [stp]
    push_cast at hc ⊢
    linear_combination hc - (N : ℂ) / 2 * f.coeff (i + 1) * h

end AC
