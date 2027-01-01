module

public import Gichev.Extension.SignedCrossing
public import Gichev.Three.PlaneSpectrum

@[expose] public section

noncomputable section
namespace ForgetDB.Harmonics.Signed.Gichev.Spectrum
open Finset Filter Topology unitInterval Real

namespace Prescribe
open MvPolynomial

abbrev Bin := MvPolynomial (Fin 2) ℝ
def pt (z : ℂ) : Fin 2 → ℝ := ![z.re,z.im]
def line (x : ℝ) : Bin := C (cos x)*X 1 - C (sin x)*X 0
def along (x : ℝ) : Bin := C (cos x)*X 0 + C (sin x)*X 1

lemma cut (r x y : ℝ) : eval (pt (rayPt r x)) (line y) = r*sin (x-y) := by
  simp [pt,line,rayPt,phase,sin_sub]; ring
lemma proj (r x : ℝ) : eval (pt (rayPt r x)) (along x) = r := by
  simp [pt,along,rayPt,phase]
  linear_combination r * cos_sq_add_sin_sq x

variable {k i j : ℕ} {r : ℝ}

lemma sep (hi : i < k) (hj : j < k) (h : i ≠ j) :
    sin (ray k j - ray k i) ≠ 0 := by
  have kp : (0:ℝ) < k := by exact_mod_cast (Nat.zero_le i).trans_lt hi
  have lt (p q : ℕ) (hp : p < q) : ray k p < ray k q :=
    div_lt_div_of_pos_right (mul_lt_mul_of_pos_right (by exact_mod_cast hp) pi_pos) kp
  have up : ray k k = π := by unfold ray; field_simp
  have lo (p : ℕ) : 0 ≤ ray k p := by unfold ray; positivity
  rcases h.lt_or_gt with h|h
  · exact (sin_pos_of_pos_of_lt_pi (sub_pos.mpr (lt _ _ h))
      ((sub_le_self _ (lo i)).trans_lt ((lt _ _ hj).trans_eq up))).ne'
  · rw [←neg_sub,sin_neg]
    exact neg_ne_zero.mpr (sin_pos_of_pos_of_lt_pi (sub_pos.mpr (lt _ _ h))
      ((sub_le_self _ (lo j)).trans_lt ((lt _ _ hi).trans_eq up))).ne'

def mask (k j : ℕ) : Bin :=
  (∏ i ∈ (range k).erase j, line (ray k i))^2

lemma dark (hj : j < k) (h : j ≠ i) (r : ℝ) :
    eval (pt (rayPt r (ray k j))) (mask k i) = 0 := by
  rw [mask,map_pow,map_prod,prod_eq_zero (mem_erase.mpr ⟨h,mem_range.mpr hj⟩)
    (by rw [cut,sub_self,sin_zero,mul_zero])]
  norm_num

lemma light (hj : j < k) (hr : r ≠ 0) :
    0 < eval (pt (rayPt r (ray k j))) (mask k j) := by
  rw [mask,map_pow,map_prod]
  apply sq_pos_of_ne_zero
  apply prod_ne_zero_iff.mpr
  intro i hi
  obtain ⟨h,hi⟩ := mem_erase.mp hi
  rw [cut]
  exact mul_ne_zero hr (sep (mem_range.mp hi) hj h)

def select (k : ℕ) (s : ℕ → ℝ) : Bin :=
  ∑ i ∈ range k, mask k i * (if s (i+k) = s i then C (s i) else C (s i)*along (ray k i))

lemma select_eq (s : ℕ → ℝ) (hj : j < k) (r : ℝ) :
    eval (pt (rayPt r (ray k j))) (select k s) =
      eval (pt (rayPt r (ray k j))) (mask k j) *
        (if s (j+k) = s j then s j else s j*r) := by
  rw [select,map_sum,sum_eq_single_of_mem j (mem_range.mpr hj)]
  · split <;> simp [*,proj]
  intro i _ h
  rw [map_mul,dark hj (Ne.symm h),zero_mul]

lemma anti (hk : k > 0) (j : ℕ) (r : ℝ) :
    rayPt r (ray k (j+k)) = rayPt (-r) (ray k j) := by
  have he : ray k (j+k) = ray k j + π := by unfold ray; push_cast; field_simp
  rw [he]
  simp only [rayPt,phase,Complex.ofReal_add,add_mul,Complex.exp_add, Complex.exp_pi_mul_I]
  simp
end Prescribe
end ForgetDB.Harmonics.Signed.Gichev.Spectrum
end
