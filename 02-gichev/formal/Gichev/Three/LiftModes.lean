module

public import Gichev.Three.Modes
public import Gichev.Three.Jets

@[expose] public section

noncomputable section
namespace SplitRoots
open Polynomial ForgetDB.Harmonics.Angular Filter Topology

open Real Finset ForgetDB.Harmonics
abbrev V := ℝ → ℝ → ℝ → ℝ
def Unit3 (x y t : ℝ) := x^2+y^2+t^2=1
def Represents (n : ℕ) (f : V) : Prop :=
  ∃ p : Signed.Form, Signed.Harmonic n p ∧ ∀ x y t, Unit3 x y t →
    MvPolynomial.eval ![x,y,t] p = f x y t

lemma represent {n : ℕ} {f : V}
    (h : Has n (fun z t => f (radius z*cos t) (radius z*sin t) z)) :
    Represents n f := by
  obtain ⟨A,hA⟩ := h
  obtain ⟨p,hp,ep⟩ := Cartesian.realize A
  refine ⟨p,hp,?_⟩
  intro x y t hu
  let s : Signed.Space := (EuclideanSpace.equiv (Fin 3) ℝ).symm ![x,y,t]
  have hs : s ∈ Metric.sphere (0:Signed.Space) 1 := by
    rw [Metric.mem_sphere,dist_zero_right]
    have eq : ‖s‖^2 = 1 := by
      rw [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_three]
      exact hu
    nlinarith [norm_nonneg s]
  obtain ⟨z,hz,a,ha⟩ := Cartesian.covers ⟨s,hs⟩
  have he : ![x,y,t] = Cartesian.point z a := ha
  have ex : x = radius z*cos a := congrFun he 0
  have ey : y = radius z*sin a := congrFun he 1
  have et : t = z := congrFun he 2
  rw [he,ep z hz a,ex,ey,et]
  exact hA z hz a

def F (n : ℕ) (e c : ℝ) : V :=
  fun x y t => deform (L n) e t (x^2-y^2) (c*x)

theorem is_harmonic (n : ℕ) (e c : ℝ) : Represents n (F n e c) := by
  have H := (((zonal n).add (mode_ok n 2 (by decide) e)).add
    (mode_ok n 4 (by decide) (e^2/8))).add (mode_ok n 1 (by decide) (e^3*c))
  obtain ⟨A,hA⟩ := H
  apply represent
  refine ⟨A,?_⟩
  intro z hz t
  have R : radius z^2=1-z^2 := Real.sq_sqrt (by nlinarith [hz.1,hz.2])
  have two : radius z^2 * cos (2*t) = (radius z*cos t)^2-(radius z*sin t)^2 := by
    rw [two_mul,cos_add];ring
  have four : radius z^4 * cos (4*t) =
      quad z ((radius z*cos t)^2-(radius z*sin t)^2) := by
    rw [show (4:ℝ)*t = 2*(2*t) by ring,cos_two_mul,quad,←two,←R]
    ring
  rw [hA z hz t]
  dsimp only [F,deform,twist,jet]
  norm_num only [Nat.cast_ofNat,Nat.cast_one,one_mul,pow_one]
  rw [two,four]
  change (L n).eval z + e*_*(L n).derivative.derivative.eval z + e^2/8*_*(L n).derivative.derivative.derivative.derivative.eval z + e^3*c*_*(L n).derivative.eval z = _
  ring

end SplitRoots
