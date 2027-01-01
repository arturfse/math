module

public import Gichev.Extension.QuarticKernel

@[expose] public section

noncomputable section
namespace Conic.Five
open Niven (Q)
open MvPolynomial Finset

def cube (x y z : Vec) (r : ℝ) : Form :=
  X 0*Q (x 0) (x 1) (x 2) + X 1*Q (y 1) (y 0) (y 2) +
    X 2*Q (z 1) (z 2) (z 0) + C r*X 0*X 1*X 2

def T (a b c : ℝ) (x : Vec) : Vec :=
  ![(7*a+b+c)*x 0+a*(3*x 0+x 1+x 2),
    (3*a+5*b+c)*x 1+b*(3*x 0+x 1+x 2),
    (3*a+b+5*c)*x 2+c*(3*x 0+x 1+x 2)]

set_option maxHeartbeats 1100000 in
theorem cube_expansion {p : Form} (hp : p.IsHomogeneous 3) : ∃ x y z r,p = cube x y z r := by
  have h (i : Fin 3) : (pderiv i p).IsHomogeneous 2 := hp.pderiv
  obtain ⟨a,b,c,d,e,f,h₀⟩ := quadratic_expansion (h 0)
  obtain ⟨A,B,C',D,E,F',h₁⟩ := quadratic_expansion (h 1)
  obtain ⟨i,j,k,l,m,n,h₂⟩ := quadratic_expansion (h 2)
  refine ⟨![a/3,(b+D)/3,(c+m)/3],![B/3,(A+d)/3,(C'+n)/3],
    ![k/3,(i+e)/3,(j+F')/3],(f+E+l)/3,?_⟩
  apply MvPolynomial.funext
  intro t
  have eq := congrArg (eval t) hp.sum_X_mul_pderiv
  rw [Fin.sum_univ_three,h₀,h₁,h₂,nsmul_eq_mul] at eq
  simp [cube,Q] at eq ⊢
  linear_combination -eq/3

set_option maxHeartbeats 1300000 in
theorem cube_zero {x y z : Vec} {r : ℝ} (h : cube x y z r = 0) :
    x=0 ∧ y=0 ∧ z=0 ∧ r=0 := by
  have h₀ := congrArg (eval ![1,0,0]) h
  have h₁ := congrArg (eval ![0,1,0]) h
  have h₂ := congrArg (eval ![0,0,1]) h
  have h₃ := congrArg (eval ![1,1,0]) h
  have h₄ := congrArg (eval ![1,-1,0]) h
  have h₅ := congrArg (eval ![1,0,1]) h
  have h₆ := congrArg (eval ![1,0,-1]) h
  have h₇ := congrArg (eval ![0,1,1]) h
  have h₈ := congrArg (eval ![0,1,-1]) h
  have h₉ := congrArg (eval ![1,1,1]) h
  simp [cube,Q] at h₀ h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉
  have hx : x=0 := by funext i; fin_cases i <;> simp <;> linarith
  have hy : y=0 := by funext i; fin_cases i <;> simp <;> linarith
  have hz : z=0 := by funext i; fin_cases i <;> simp <;> linarith
  exact ⟨hx,hy,hz,by simpa [hx,hy,hz] using h₉⟩

theorem T₀ (a b c : ℝ) (x : Vec) : T a b c x 0 = (7*a+b+c)*x 0+a*(3*x 0+x 1+x 2) := rfl
theorem T₁ (a b c : ℝ) (x : Vec) : T a b c x 1 = (3*a+5*b+c)*x 1+b*(3*x 0+x 1+x 2) := rfl
theorem T₂ (a b c : ℝ) (x : Vec) : T a b c x 2 = (3*a+b+5*c)*x 2+c*(3*x 0+x 1+x 2) := rfl

set_option maxHeartbeats 3000000 in
theorem lap_cube (a b c : ℝ) (x y z : Vec) (r : ℝ) :
    lap (Q a b c * cube x y z r) =
    2 * cube (T a b c x) (T b a c y) (T c a b z) (3*(a+b+c)*r) := by
  simp only [lap,cube,Q,T₀,T₁,T₂,
    pow_two,map_add,map_mul,map_ofNat,Derivation.leibniz,pderiv_C,
    pderiv_X_self,h01,h02,h10,h12,h20,h21,smul_eq_mul,mul_zero,
    add_zero,zero_add,mul_one]
  ring

theorem cube_kernel {a b c : ℝ} {p : Form} (hp : p.IsHomogeneous 3)
    (h : lap (Q a b c*p)=0) : ∃ x y z r, p=cube x y z r ∧ T a b c x=0 ∧
      T b a c y=0 ∧ T c a b z=0 ∧ 3*(a+b+c)*r=0 := by
  obtain ⟨x,y,z,r,rfl⟩ := cube_expansion hp
  rw [lap_cube] at h
  exact ⟨x,y,z,r,rfl,cube_zero ((mul_eq_zero.mp h).resolve_left (by norm_num))⟩
end Conic.Five
end
