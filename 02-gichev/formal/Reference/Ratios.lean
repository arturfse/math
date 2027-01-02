module
public import Reference.Diagonal

-- Comparator reference only. The two diagonal cones and their parameters.
@[expose] public section
noncomputable section
open Finset Filter Topology
open scoped ContDiff
namespace Niven
open MvPolynomial Conic
def Q (a b c : ℝ) : Form := C a*X 0^2 + C b*X 1^2 + C c*X 2^2
end Niven
namespace Conic.Five
open MvPolynomial
open Real
open Niven (Q)
def plus := 1+2*Real.sqrt 2
def minus := 1-2*Real.sqrt 2
def A₀ (s : ℝ) := (s+√(s^2+28*s+52))/2
def B₀ (s : ℝ) := (s-√(s^2+28*s+52))/2
def Ratio (a b c s : ℝ) :=
  (a/c=A₀ s ∧ b/c=B₀ s) ∨ (a/c=B₀ s ∧ b/c=A₀ s)

-- Paper 5.3, row 16 of the statement index.
theorem necessary {w f g : Form}
    (hw : w.IsHomogeneous 2) (wn : w ≠ 0)
    (hf : f.IsHomogeneous 5) (hg : g.IsHomogeneous 5) (lf : lap f = 0) (lg : lap g = 0)
    (h : LinearIndependent ℝ ![f,g]) (dw : w ∣ f) (dw' : w ∣ g) :
    ∃ (e : Frame) (a b c : ℝ), Orthonormal ℝ e ∧ rotate e w = Q a b c ∧
      (Simple a b c → ∃ r, (r=plus ∨ r=minus) ∧ (Ratio a b c r ∨ Ratio a c b r ∨ Ratio b c a r)) := by sorry

-- Paper 5.3, row 16 of the statement index.
theorem basis (r : ℝ) (hr : r=plus ∨ r=minus) :
    let a := A₀ r
    let b := B₀ r
    Simple a b 1 ∧ 0 < a ∧ b < 0 ∧
    LinearIndependent ℝ ![U a b,V a b] ∧ lap (U a b)=0 ∧ lap (V a b)=0 ∧
    (U a b).IsHomogeneous 5 ∧ (V a b).IsHomogeneous 5 ∧ Q a b 1 ∣ U a b ∧ Q a b 1 ∣ V a b ∧
    (∀ p : Form, p.IsHomogeneous 5 → lap p = 0 → Q a b 1 ∣ p →
      ∃ s t : ℝ, p = s • U a b + t • V a b) := by sorry

-- Paper 5.3, row 16 of the statement index.
theorem distinct {e : Frame} (he : Orthonormal ℝ e) (t : ℝ) :
    rotate e (Q (A₀ plus) (B₀ plus) 1) ≠ C t * Q (A₀ minus) (B₀ minus) 1 := by sorry

end Conic.Five
