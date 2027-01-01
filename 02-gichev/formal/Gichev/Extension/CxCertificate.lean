module

public import Gichev.Extension.CxTemplate

@[expose] public section

noncomputable section
namespace Extremal.Cx
open MvPolynomial Finset Module Filter Topology
open ForgetDB.Harmonics.Signed.Gichev.Higher

variable {κ : Type} [Fintype κ]

/-- A polynomial nonvanishing test for surjectivity of an affine-linear
family of endomorphisms through the identity. -/
theorem determinant_test {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (A : κ → Module.End ℂ V) :
    ∃ G : Poly κ, eval 0 G = 1 ∧ ∀ t : κ → ℂ, eval t G ≠ 0 →
      Function.Surjective (LinearMap.id + ∑ i, t i • A i : Module.End ℂ V) := by
  let e := Module.finBasis ℂ V
  let M := LinearMap.toMatrix e e
  let T (t : κ → ℂ) := (LinearMap.id + ∑ i, t i • A i : Module.End ℂ V)
  let N := Matrix.of fun i j =>
    C (M LinearMap.id i j) + ∑ k, X k * C (M (A k) i j)
  have he (t : κ → ℂ) : eval t N.det = (M (T t)).det := by
    rw [RingHom.map_det]
    congr 1
    ext i j
    change eval t (N i j) = _
    simp only [N,Matrix.of_apply,map_add,map_sum,map_mul,eval_C,eval_X,T,
      map_smul,Matrix.add_apply,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
  refine ⟨N.det,?_,fun t ht => ?_⟩
  · rw [he]
    simp [T,M]
  rw [he] at ht
  exact (LinearEquiv.ofIsUnitDet (v:=e) (v':=e) (f:=T t)
    (isUnit_iff_ne_zero.mpr ht)).surjective

variable {ι : Type} [Fintype ι] {r : ℕ}

theorem reduction_test {k : ι} {S : (κ → ℂ) → Set (ι → ℂ)}
    (h : ∀ p : H ι (r+1), ∃ (a : κ → H ι (r+1)) (b : H ι r),
      ∀ t : κ → ℂ, ∀ z ∈ S t,
        atPoint (r+1) z p + ∑ i, t i * atPoint (r+1) z (a i) = z k * atPoint r z b) :
    ∃ G : Poly κ, eval 0 G = 1 ∧ ∀ t, eval t G ≠ 0 → Reduction k (S t) r := by
  let e := Module.finBasis ℂ (H ι (r+1))
  choose a b hab using fun i => h (e i)
  let A (i : κ) : Module.End ℂ (H ι (r+1)) := e.constr ℂ (fun j => a j i)
  let B := e.constr ℂ b
  obtain ⟨G,hG,hG'⟩ := determinant_test A
  refine ⟨G,hG,fun t ht p => ?_⟩
  let T := (LinearMap.id + ∑ i, t i • A i : Module.End ℂ (H ι (r+1)))
  obtain ⟨w,rfl⟩ := hG' t ht p
  refine ⟨B w,fun z hz => ?_⟩
  have E : (atPoint (r+1) z).comp T = z k • (atPoint r z).comp B := by
    apply e.ext
    intro j
    simpa [T,A,B,LinearMap.sum_apply] using hab j t z hz
  exact LinearMap.congr_fun E w

omit [Fintype κ] in
/-- A polynomial with nonzero constant coefficient cannot vanish on a
real open ball. Restrict it to a line through the origin. -/
theorem dense_real {G : Poly κ} (h : eval 0 G = 1) :
    Dense {x : κ → ℝ | eval (fun i => (x i:ℂ)) G ≠ 0} := by
  intro x
  have ray (P : Poly κ) : ∃ q : Polynomial ℂ, ∀ t : ℝ,
      q.eval (t:ℂ) = eval (fun i => ((t * x i : ℝ) : ℂ)) P := by
    induction P using MvPolynomial.induction_on with
    | C c => exact ⟨Polynomial.C c,by simp⟩
    | add a b ha hb =>
      obtain ⟨p,hp⟩ := ha
      obtain ⟨q,hq⟩ := hb
      exact ⟨p+q,by simp [hp,hq]⟩
    | mul_X a i ha =>
      obtain ⟨p,hp⟩ := ha
      exact ⟨p * (Polynomial.X * Polynomial.C (x i:ℂ)),by
        intro t
        rw [Polynomial.eval_mul,Polynomial.eval_mul,Polynomial.eval_X,Polynomial.eval_C,hp,
          map_mul,eval_X,Complex.ofReal_mul]⟩
  obtain ⟨q,hq⟩ := ray G
  have hn : q ≠ 0 := by
    intro hz
    have H := hq 0
    simp only [hz,Polynomial.eval_zero,zero_mul,Complex.ofReal_zero] at H
    exact zero_ne_one (H.trans h)
  have hf : ∀ᶠ t : ℂ in cofinite, ¬q.IsRoot t :=
    eventually_cofinite.mpr (by simpa using Polynomial.finite_setOfPred_isRoot hn)
  have ht : Tendsto (fun t : ℝ => t • x) (𝓝[≠] (1:ℝ)) (𝓝 x) := by
    simpa using! (continuousAt_id.smul (continuousAt_const (y:=x)) :
      ContinuousAt (fun t : ℝ => t • x) 1).tendsto.mono_left
        (nhdsWithin_le_nhds (s:={1}ᶜ))
  apply mem_closure_of_tendsto ht
  filter_upwards [(Complex.ofReal_injective.tendsto_cofinite.eventually hf).filter_mono
    (nhdsNE_le_cofinite 1)] with t ht
  intro hz
  exact ht ((hq t).trans hz)

end Extremal.Cx
end
