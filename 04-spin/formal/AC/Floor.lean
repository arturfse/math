module

public import AC.Main

@[expose] public section

/-!
# Spin `t + 1/2` and order `t`
-/

namespace AC

/-- Order `t` at spin `j = t + 1/2` is possible only for `t ≤ 3`. -/
theorem floor_order {t : ℕ} (ht : 1 ≤ t) {ψ : Fin (2 * t + 1 + 1) → ℂ}
    (h : Anticoherent (2 * t + 1) t ψ) : t ≤ 3 := by
  have hb := anticoherent_bound (by omega) ht h
  by_contra hcon
  push Not at hcon
  rcases Nat.lt_or_ge t 5 with h5 | h5
  · obtain rfl : t = 4 := by omega
    have := tight_necessary (t := 4) (by norm_num) (ψ := ψ) h
    omega
  · have h4 : (t + 2) ^ 2 < 4 * (2 * t + 1 + 1) := by omega
    nlinarith

end AC
