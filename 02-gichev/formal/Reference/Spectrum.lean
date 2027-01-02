module
public import Reference.Germs

-- Comparator reference only. Crossing signs, fixed leading terms and polynomial remainders.
@[expose] public section
noncomputable section
open Finset Filter Topology
open scoped ContDiff
namespace ForgetDB.Harmonics.Signed.Gichev.Spectrum
open Real unitInterval InnerProductSpace
def Loop (F : ℝ → ℝ) : Prop := Continuous F ∧ F (2*π) = F 0
def ray (k j : ℕ) := (j:ℝ)*π/k
def Separate (k l : ℕ) (C : ℂ) := ∀ x, sn k x = 0 → piece l C (phase x) ≠ 0
def Planar (k l : ℕ) (B : ℝ) (D : ℤ) :=
  ∃ u v, Leading u k 1 ∧ Leading v l B ∧ LocalDegree (couple u v) D
def sgn (x : ℝ) : ℝ := if 0 < x then 1 else if x < 0 then -1 else 0

-- Paper 2.3, row 13 of the statement index.
theorem crossing {k : ℕ} {V : ℝ → ℝ} {D : ℤ} (hk : 0 < k) (v : Loop V)
    (hw : Winds (w (sn k) V) D) :
    (D:ℝ) * 2 = - ∑ j ∈ range (2*k), (-1:ℝ)^j * sgn (V (ray k j)) := by sorry

-- Paper 2.6 and 2.7, row 17 of the statement index.
theorem separated_sign {k l : ℕ} {u b : ℝ} {D : ℤ} {C : ℂ} {U V : ℂ → ℝ}
    (hk : k > 0) (hl : l > 0) (sep : Separate k l C)
    (hu : Leading U k 1) (hv : Leading V l C) (h : LocalDegree (couple U V) D)
    (hb : b > 0) (e : ∀ x, piece l C (phase x) = b * rot l u x) :
    let g := k.gcd l
    let a := k/g
    let c := l/g
    (D:ℝ) = if a%2=1 ∧ c%2=1 then -(g:ℝ)*(-1:ℝ)^((a-1)/2)*sgn (cos (a*u)) else 0 := by sorry

section
variable {k l : ℕ} {C E : ℂ} {D : ℤ}

-- Paper 2.6, row 2 of the statement index.
theorem shared_spectrum (hk : k > 0) (hl : l > 0) (hc : C ≠ 0) (he : E ≠ 0)
    (h : SharedRay k l C E) :
    PairRange k l C E D ↔ D = 0 ∨ D.natAbs ∣ k.gcd l := by sorry

-- Paper 2.6, row 2 of the statement index.
theorem separate_restriction (hk : k > 0) (hl : l > 0) (hc : C ≠ 0)
    (h : ¬SharedRay k l C E) (H : PairRange k l C E D) :
    D = 0 ∨ D.natAbs = k.gcd l := by sorry

-- Paper 2.6, row 2 of the statement index.
theorem separate_unique (hk : k > 0) (hl : l > 0) (hc : C ≠ 0)
    (h : ¬SharedRay k l C E) : ∃! D, PairRange k l C E D := by sorry

-- Paper 2.6, row 3 of the statement index.
theorem all_planar_indices (hk : k > 0) (hl : l > 0) :
    (∃ C E, C ≠ 0 ∧ E ≠ 0 ∧ PairRange k l C E D) ↔
      D = 0 ∨ D.natAbs ∣ k.gcd l := by sorry

-- Paper 2.3, row 21 of the statement index.
theorem gcd_six_example :
    let u : ℂ → ℝ := fun z => (z^12).im
    let v : ℂ → ℝ := fun z => (z^18).im + (z^21).im + (z^24).re
    Leading u 12 1 ∧ Leading v 18 1 ∧ LocalDegree (couple u v) (-3) ∧ ¬ Planar 12 18 1 4 := by sorry

end
namespace Prescribe
open MvPolynomial
abbrev Bin := MvPolynomial (Fin 2) ℝ
def pt (z : ℂ) : Fin 2 → ℝ := ![z.re,z.im]
def corrected (l : ℕ) (B : ℝ) (P : Bin) (z : ℂ) :=
  piece l B z + Complex.normSq z ^ l * eval (pt z) P

-- Paper 2.3, row 13 of the statement index.
theorem all_intermediate {k l : ℕ} {B : ℝ} {D : ℤ}
    (hk : k > 0) (hl : l > 0) (hb : B ≠ 0)
    (hd : D.natAbs ≤ k.gcd l) :
    ∃ P : Bin, (∀ x, Tendsto (fun r : ℝ => corrected l B P (rayPt r x) / r^l)
      (𝓝[>] 0) (𝓝 (B*sn l x))) ∧
      LocalDegree (couple (piece k 1) (corrected l B P)) D := by sorry

end Prescribe

end ForgetDB.Harmonics.Signed.Gichev.Spectrum
