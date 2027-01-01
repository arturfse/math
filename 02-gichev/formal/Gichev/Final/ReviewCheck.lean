module

public import Gichev.Three.Table
public import Gichev.Three.FixedForms

@[expose] public section

open ForgetDB.Harmonics.Signed ForgetDB.Harmonics.Signed.Gichev

/-- A direct packaging of the two extant lemmas. Every point counts once.
No transversality or finiteness assumption in the lower bound. -/
theorem sphere_two_distinct (n : ℕ) (hn : 0 < n) :
    (∀ p q, Harmonic n p → Harmonic n q → (2 : ℕ∞) ≤ ENat.card (SphereZero p q)) ∧
    ∃ p q, Harmonic n p ∧ Harmonic n q ∧ ENat.card (SphereZero p q) = 2 := by
  constructor
  · intro p q hp hq
    cases finite_or_infinite (SphereZero p q) with
    | inl h =>
      let _ := h
      rw [ENat.card_eq_coe_natCard]
      exact_mod_cast equal_points hn hp hq
    | inr h =>
      let _ := h
      rw [ENat.card_eq_top_of_infinite]
      exact le_top
  obtain ⟨p,q,hp,hq,h,_⟩ := sphere_gcd_sharp hn
  refine ⟨p,q,hp,hq,?_⟩
  let _ : Finite (SphereZero p q) := Nat.finite_of_card_ne_zero (by rw [h];decide)
  rw [ENat.card_eq_coe_natCard,h]
  norm_num

#check sphere_two_distinct
#check Extremal.sphere_min
#check SplitRoots.sphere_table
#check sphere_gcd
#check gichev_intrinsic
#check Spectrum.shared_spectrum
#check Spectrum.separate_unique
