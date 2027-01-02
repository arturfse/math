module
public import Reference.Spectrum
public import Reference.Zeros

-- Comparator reference only. Different principal parts and a single angular mode.
@[expose] public section
noncomputable section
open Finset Filter Topology
open scoped ContDiff
namespace ForgetDB.Harmonics.Signed.Gichev.Spectrum
open Real unitInterval InnerProductSpace
namespace EllipticExample
def cubic (z : ℂ) := (z^3).re
def quintic (z : ℂ) := z.re^2*(z^3).im + z.im^2*(z^3).im
def stretch (z : ℂ) : ℂ := ⟨z.re,√3*z.im⟩
def skew (z : ℂ) := (stretch z ^ 5).im

-- Paper 2.3, row 21 of the statement index.
theorem two_indices :
    LocalDegree (couple cubic quintic) 3 ∧ LocalDegree (couple cubic skew) (-3) := by sorry

end EllipticExample
namespace AngularMode
open MvPolynomial
open Angular (base)
def factor (n j : ℕ) (s : ℝ) :=
  (base (n-j) j).eval (cos s) / (base (n-j) j).eval 1
def rad (n j : ℕ) (s : ℝ) := sin s ^ j * factor n j s
def Lead (l : ℕ) (g : Form) (E : ℂ) :=
  ∀ t, Tendsto (fun s => eval (polarPoint s t) g / s^l)
    (𝓝[>] (0:ℝ)) (𝓝 (piece l E (phase t)))
def Degree (f g : Form) (D : ℤ) := ∀ᶠ s in 𝓝[>] (0:ℝ), Winds (polarTrace f g s) D
def Occurs (n k l : ℕ) (C E : ℂ) (D : ℤ) :=
  ∃ f g : Form, Harmonic n f ∧ Harmonic n g ∧ onChart f 0 = 0 ∧ onChart g 0 = 0 ∧
    (∀ s t, eval (polarPoint s t) f = rad n k s * piece k C (phase t)) ∧
    Lead l g E ∧ (Conic.zeroSet f g).Finite ∧ Degree f g D

-- Paper 2.6 and 2.7, row 17 of the statement index.
theorem mode_spectrum {k l : ℕ} {C E : ℂ}
    (hk : k > 0) (hl : l > 0) (hc : C ≠ 0) (he : E ≠ 0) :
    ∀ᶠ n in atTop, ∀ D : ℤ, Occurs n k l C E D ↔ PairRange k l C E D := by sorry

end AngularMode
end ForgetDB.Harmonics.Signed.Gichev.Spectrum
