module

public import Susceptibility.Graph.Tree
public import Susceptibility.Graph.Bernstein

/-!
Interval certificates for H and its derivative. For t ≥ 0 substitute
x = (a+b*t)/(8+8*t) and clear the denominator. The bit test inspects
the resulting integer polynomial after subtracting the target.
-/

@[expose] public section
noncomputable section
open Polynomial Set
namespace Susceptibility.Graph.Packed
open Susceptibility.Graph.Packed.Tree

def cross {R : Type} [CommRing R] (s : Tree) (d : ℕ) (u v : R) :=
  hom id 0 u v s * hom id (d+2) u v s - hom id 1 u v s * hom id (d+1) u v s

def form {R : Type} [CommRing R] (s : Tree) (d : ℕ) (u v : R) (sign target : ℤ) :=
  cross s d u v * (sign * 10^8 : ℤ) - (target * 2^2640 : ℤ) * v^(766-d)

def envelope (s : Tree) (d : ℕ) (a b sign target : ℤ) :=
  let v : ℤ := 8+8*1
  let h := fun j => hom (fun c => |c|) j (|a|+|b| * 1) v s
  (h 0 * h (d+2) + h 1 * h (d+1)) * |sign * 10^8| + |target * 2^2640| * v^(766-d)

def transformed (s : Tree) (d : ℕ) (a b sign target : ℤ) :=
  form s d (C a+C b*X) (8+8*X) sign target

theorem form_bound (s : Tree) (d : ℕ) (a b sign target : ℤ) :
    Bound (transformed s d a b sign target) (envelope s d a b sign target) := by
  have hp := (Bound.const a).add ((Bound.const b).mul Bound.var)
  have he : Bound (8 : Polynomial ℤ) 8 := by simpa using Bound.const 8
  have hq := he.add (he.mul Bound.var)
  have h := fun j => Tree.bound hp hq j s
  exact ((((h 0).mul (h (d+2))).sub ((h 1).mul (h (d+1)))).mul
    (Bound.int _)).sub ((Bound.int _).mul (hq.pow _))

theorem form_map {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    (s : Tree) (d : ℕ) (u v : R) (sign target : ℤ) :
    f (form s d u v sign target) = form s d (f u) (f v) sign target := by
  simp only [form, cross, map_mul, map_sub, map_pow, map_intCast, Tree.hom_map]

def verifies (s : Tree) (k n d : ℕ) (a b sign target : ℤ) :=
  let t : ℤ := 2^(k+1)
  decide (envelope s d a b sign target < 2^k) &&
    valid k n (form s d (a+b*t) (8+8*t) sign target)

theorem verified {s : Tree} {k n d : ℕ} {a b sign target : ℤ}
    (h : verifies s k n d a b sign target = true) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ form s d ((a : ℝ)+b*t) (8+8*t) sign target := by
  simp only [verifies, Bool.and_eq_true, decide_eq_true_eq] at h
  have H := form_bound s d a b sign target
  have hv : valid k n ((transformed s d a b sign target).eval (2^(k+1))) = true := by
    change valid k n ((evalRingHom _) (transformed _ _ _ _ _ _)) = true
    rw [transformed, form_map]
    simpa using h.2
  have hr := nonnegative _ (fun i => (H.coeff i).trans_lt h.1) hv ht
  rw [eval_map] at hr
  change 0 ≤ eval₂RingHom (Int.castRingHom ℝ) t (transformed s d a b sign target) at hr
  rw [transformed, form_map] at hr
  have hC : ∀ a : ℤ, eval₂RingHom (Int.castRingHom ℝ) t (C a) = (a : ℝ) :=
    fun a => eval₂_C _ _
  have hX : eval₂RingHom (Int.castRingHom ℝ) t X = t := eval₂_X _ _
  simp only [map_add, map_mul, hC, hX, map_ofNat] at hr
  exact hr

def numPolynomial (p : Polynomial ℝ) (d : ℕ) :=
  p * (derivative^[d+2]) p - p.derivative * (derivative^[d+1]) p

set_option exponentiation.threshold 3000 in
theorem cross_eq {s : Tree} (h : s.good 0 385 = true) {d : ℕ} (hd : d ≤ 1)
    {u v : ℝ} (hv : 0 < v) :
    cross s d u v = (2^2640 : ℝ) * v^(766-d) *
      (numPolynomial s.candidate d).eval (u/v) := by
  rw [cross, hom_candidate h (by omega) hv, hom_candidate h (by omega) hv,
    hom_candidate h (by omega) hv, hom_candidate h (by omega) hv,
    numPolynomial, eval_sub, eval_mul, eval_mul]
  have h1 : (384-0)+(384-(d+2)) = 766-d := by omega
  have h2 : (384-1)+(384-(d+1)) = 766-d := by omega
  have hv1 : v^(384-0)*v^(384-(d+2)) = v^(766-d) := by rw [← pow_add, h1]
  have hv2 : v^(384-1)*v^(384-(d+1)) = v^(766-d) := by rw [← pow_add, h2]
  simp only [Function.iterate_zero_apply, Function.iterate_one]
  linear_combination
    2^2640 * s.candidate.eval (u/v) * ((derivative^[d+2]) s.candidate).eval (u/v) * hv1 -
    2^2640 * s.candidate.derivative.eval (u/v) * ((derivative^[d+1]) s.candidate).eval (u/v) * hv2

set_option exponentiation.threshold 3000 in
theorem interval_lower {s : Tree} {k n d : ℕ} {a b sign target : ℤ}
    (hs : s.good 0 385 = true) (hd : d ≤ 1) (hab : (a : ℝ)/8 < b/8)
    (h : verifies s k n d a b sign target = true) (x : ℝ)
    (hx : x ∈ Icc ((a : ℝ)/8) (b/8)) :
    (target : ℝ) / 10^8 ≤ sign * (numPolynomial s.candidate d).eval x := by
  let V := numPolynomial s.candidate d
  have hc : IsClosed {y : ℝ | (target : ℝ)/10^8 ≤ sign * V.eval y} :=
    isClosed_le continuous_const (continuous_const.mul V.differentiable.continuous)
  rw [← closure_Ico hab.ne] at hx
  refine closure_minimal ?_ hc hx
  intro y hy
  have hy' : 0 < (b : ℝ) - 8*y := by linarith [hy.2]
  let t := (8*y-a)/(b-8*y)
  have ht : 0 ≤ t := div_nonneg (by linarith [hy.1]) hy'.le
  have hv : 0 < 8+8*t := by positivity
  have he : ((a : ℝ)+b*t)/(8+8*t) = y := by
    rw [div_eq_iff hv.ne']
    unfold t
    field_simp
    ring
  have H := verified h ht
  rw [form, cross_eq hs hd hv, he] at H
  push_cast at H
  change (target : ℝ)/10^8 ≤ sign * (numPolynomial s.candidate d).eval y
  rw [div_le_iff₀ (by norm_num)]
  apply le_of_mul_le_mul_left _ (show (0 : ℝ) < 2^2640*(8+8*t)^(766-d) by positivity)
  linarith

theorem num_zero (p : Polynomial ℝ) : numPolynomial p 0 = polyNumerator p := by
  simp [numPolynomial, polyNumerator, sq, Function.iterate_succ_apply']

theorem num_one (p : Polynomial ℝ) : numPolynomial p 1 = (polyNumerator p).derivative := by
  simp [numPolynomial, polyNumerator, sq, derivative_mul, Function.iterate_succ_apply']
  ring

end Susceptibility.Graph.Packed
