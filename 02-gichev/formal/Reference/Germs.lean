module
public import Reference.Signed

-- Comparator reference only. Harmonic leading terms and planar local degree.
@[expose] public section
noncomputable section
open Finset Filter Topology
open scoped ContDiff
namespace ForgetDB.Harmonics.Signed.Gichev.Spectrum
open Real unitInterval InnerProductSpace
def phase (x : ℝ) : ℂ := Complex.exp (x * Complex.I)
def rayPt (r x : ℝ) : ℂ := r * phase x
def piece (i : ℕ) (c : ℂ) (z : ℂ) : ℝ := (z^i * c).im
def couple (u v : ℂ → ℝ) (z : ℂ) : ℂ := ⟨u z,v z⟩
def ringPt (r : ℝ) (t : I) := rayPt r (((2 : ℕ) : ℝ) * π*t)
def LocalDegree (f : ℂ → ℂ) (D : ℤ) :=
  ∀ᶠ r in 𝓝[>] (0:ℝ), Winds (fun t => f (ringPt r t)) D
def Leading (u : ℂ → ℝ) (k : ℕ) (c : ℂ) : Prop :=
  HarmonicAt u 0 ∧ u 0 = 0 ∧
  ∀ x : ℝ, Tendsto (fun r : ℝ => u (rayPt r x) / r^k) (𝓝[>] 0) (𝓝 (piece k c (phase x)))
def SharedRay (k l : ℕ) (C E : ℂ) :=
  ∃ x, piece k C (phase x) = 0 ∧ piece l E (phase x) = 0
def PairRange (k l : ℕ) (C E : ℂ) (D : ℤ) :=
  ∃ u v, Leading u k C ∧ Leading v l E ∧ LocalDegree (couple u v) D
def rot (k : ℕ) (u : ℝ) (t : ℝ) := cos ((k:ℝ)*t-u)
def sn (k : ℕ) (t : ℝ) := sin ((k:ℝ)*t)
def w (F G : ℝ → ℝ) (t : I) := (⟨F (2*π*t),G (2*π*t)⟩ : ℂ)

end ForgetDB.Harmonics.Signed.Gichev.Spectrum
