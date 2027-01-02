module

public import AC.Main

@[expose] public section

/-!
The spin-eight example listed by M. Grassl, scaled in the factorial
basis. Only the relations b²=3, d²=−365 and their conjugates are needed.
-/
namespace AC
open ComplexConjugate

def f16 (b d : ℂ) : ℕ → ℂ := fun i =>
  if i = 0 then 23 else
  if i = 2 then 170 * b - 14 * d else
  if i = 4 then 28 * b * d - 560 else
  if i = 6 then -1302 * b - 14 * d else
  if i = 8 then 56 * b * d - 4110 else
  if i = 10 then 1302 * b + 14 * d else
  if i = 12 then 28 * b * d - 560 else
  if i = 14 then -170 * b + 14 * d else
  if i = 16 then 23 else
  0

set_option maxHeartbeats 6000000
set_option maxRecDepth 8000

lemma spinEight1 (b d p q z : ℂ) (_hb : b ^ 2 = 3) (_hd : d ^ 2 = -365)
    (hb' : conj b = b) (hd' : conj d = -d) (_h : z ^ 2 + 4 * (p * q) = 1) :
    expv 16 p q z (f16 b d) 1 = 0 := by
  simp [expv, Fin.sum_univ_succ, stp, f16, Nat.factorial, hb', hd', map_ofNat]
  ring

lemma spinEight2 (b d p q z : ℂ) (hb : b ^ 2 = 3) (hd : d ^ 2 = -365)
    (hb' : conj b = b) (hd' : conj d = -d) (h : z ^ 2 + 4 * (p * q) = 1) :
    expv 16 p q z (f16 b d) 2 = 3942188379537408000 := by
  simp [expv, Fin.sum_univ_succ, stp, f16, Nat.factorial, hb', hd', map_ofNat]
  linear_combination (-3745618329600 * (735 * d ^ 2 * p * q + 77 * d ^ 2 * z ^ 2 + 6335 * d * p ^ 2 - 6335 * d * q ^ 2 - 515355 * p * q - 106320 * z ^ 2)) * hb +
    (-3329854695014400 * (4 * p * q + z ^ 2)) * hd +
    (3942188379537408000) * h

lemma spinEight3 (b d p q z : ℂ) (_hb : b ^ 2 = 3) (hd : d ^ 2 = -365)
    (hb' : conj b = b) (hd' : conj d = -d) (_h : z ^ 2 + 4 * (p * q) = 1) :
    expv 16 p q z (f16 b d) 3 = 0 := by
  simp [expv, Fin.sum_univ_succ, stp, f16, Nat.factorial, hb', hd', map_ofNat]
  linear_combination (-27726939684864000 * b * z * (p ^ 2 + q ^ 2)) * hd

lemma spinEight4 (b d p q z : ℂ) (hb : b ^ 2 = 3) (hd : d ^ 2 = -365)
    (hb' : conj b = b) (hd' : conj d = -d) (h : z ^ 2 + 4 * (p * q) = 1) :
    expv 16 p q z (f16 b d) 4 = 169514100320108544000 := by
  simp [expv, Fin.sum_univ_succ, stp, f16, Nat.factorial, hb', hd', map_ofNat]
  linear_combination (-3745618329600 * (16170 * d ^ 2 * p ^ 4 + 131880 * d ^ 2 * p ^ 2 * q ^ 2 + 51863 * d ^ 2 * p * q * z ^ 2 + 16170 * d ^ 2 * q ^ 4 + 1232 * d ^ 2 * z ^ 4 + 1048460 * d * p ^ 3 * q + 1132355 * d * p ^ 2 * z ^ 2 - 1048460 * d * p * q ^ 3 - 1132355 * d * q ^ 2 * z ^ 2 + 13378050 * p ^ 4 - 86142480 * p ^ 2 * q ^ 2 - 49227615 * p * q * z ^ 2 + 13378050 * q ^ 4 - 3524805 * z ^ 4)) * hb +
    (-26219328307200 * (7770 * p ^ 4 + 78052 * p ^ 2 * q ^ 2 + 62336 * p * q * z ^ 2 + 7770 * q ^ 4 + 3907 * z ^ 4)) * hd +
    (169514100320108544000 * (4 * p * q + z ^ 2 + 1)) * h

lemma spinEight5 (b d p q z : ℂ) (_hb : b ^ 2 = 3) (hd : d ^ 2 = -365)
    (hb' : conj b = b) (hd' : conj d = -d) (_h : z ^ 2 + 4 * (p * q) = 1) :
    expv 16 p q z (f16 b d) 5 = 0 := by
  simp [expv, Fin.sum_univ_succ, stp, f16, Nat.factorial, hb', hd', map_ofNat]
  linear_combination (-2171943608647680000 * b * z * (p ^ 2 + q ^ 2) * (4 * p * q + z ^ 2)) * hd

theorem spin_eight_witness : ∃ ψ, Anticoherent 16 5 ψ := by
  let b : ℂ := ((√3 : ℝ) : ℂ)
  let d : ℂ := ((√365 : ℝ) : ℂ) * Complex.I
  have hb : b ^ 2 = 3 := by
    unfold b
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hd : d ^ 2 = -365 := by
    unfold d
    rw [mul_pow, Complex.I_sq, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hb' : conj b = b := by simp [b]
  have hd' : conj d = -d := by simp [d]
  refine ⟨_, anticoherent_of_expv (f := f16 b d) (fun i hi => ?_) ⟨0, by decide, by norm_num [f16]⟩ ?_⟩
  · simp only [f16]; split_ifs <;> first | omega | rfl
  · intro k h1 h2
    interval_cases k
    · exact ⟨0, fun p q z h => spinEight1 b d p q z hb hd hb' hd' h⟩
    · exact ⟨3942188379537408000, fun p q z h => spinEight2 b d p q z hb hd hb' hd' h⟩
    · exact ⟨0, fun p q z h => spinEight3 b d p q z hb hd hb' hd' h⟩
    · exact ⟨169514100320108544000, fun p q z h => spinEight4 b d p q z hb hd hb' hd' h⟩
    · exact ⟨0, fun p q z h => spinEight5 b d p q z hb hd hb' hd' h⟩

theorem spin_eight_ceiling (t : ℕ) {ψ : Fin (16 + 1) → ℂ} (h : Anticoherent 16 t ψ) :
    t ≤ 5 := by
  by_contra ht
  have hh : Anticoherent 16 6 ψ := ⟨h.1, fun k hk hk' => h.2 k hk (by omega)⟩
  have hf := tight_necessary (t := 6) (by decide) (ψ := ψ) hh
  omega

end AC
