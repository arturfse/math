module

public import AC.Examples

@[expose] public section

/-!
# The icosahedral state is anticoherent to order five
-/

namespace AC
open Matrix ComplexConjugate

theorem example_five : ∃ ψ, Anticoherent 12 5 ψ := by
  have h11 : conj (11 : ℂ) = 11 := by exact_mod_cast Complex.conj_ofReal 11
  refine ⟨_, anticoherent_of_expv (f := f12) (fun i hi => ?_) ⟨1, by norm_num, by simp [f12]⟩ ?_⟩
  · simp only [f12]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
  · intro k h1 h2
    interval_cases k
    · refine ⟨0, fun p q z _ => ?_⟩
      simp [expv, Fin.sum_univ_succ, stp, f12, Nat.factorial, h11]; ring
    · refine ⟨1995840000, fun p q z h => ?_⟩
      simp [expv, Fin.sum_univ_succ, stp, f12, Nat.factorial, h11]
      linear_combination 1995840000 * h
    · refine ⟨0, fun p q z _ => ?_⟩
      simp [expv, Fin.sum_univ_succ, stp, f12, Nat.factorial, h11]; ring
    · refine ⟨49896000000, fun p q z h => ?_⟩
      simp [expv, Fin.sum_univ_succ, stp, f12, Nat.factorial, h11]
      linear_combination 49896000000 * (z ^ 2 + 4 * (p * q) + 1) * h
    · refine ⟨0, fun p q z _ => ?_⟩
      simp [expv, Fin.sum_univ_succ, stp, f12, Nat.factorial, h11]; ring

end AC
