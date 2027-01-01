module

public import Susceptibility.Graph.DensityJet

/-!
Taylor truncation and the finite weighted coefficient comparison in §5.
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory Polynomial Finset
namespace Susceptibility.Graph
open Packed

def integratedJet (n : ℕ) := ∫ u in Set.Ioc (0:ℝ) 1, realJet n u

def realCoefficient (n : ℕ) := integratedJet n / n.factorial

def taylorCut (d : ℕ) (z : ℝ) :=
  ∑ n ∈ range (385-d), (z^n/n.factorial) * integratedJet (n+d)

theorem taylor_cutoff {d : ℕ} (hd : d < 4) {z : ℝ} (hz : |z| ≤ 3) :
    |truncated d z - taylorCut d z| ≤ 1 / 2^150 := by
  let f := fun (n : ℕ) (u : ℝ) => (z^n/n.factorial) * realJet (n+d) u
  have hi : ∀ n ∈ range (385-d), IntegrableOn (f n) (Set.Ioc 0 1) := by
    intro n _
    exact ((realJet_continuous _).integrableOn_Icc.mono_set Ioc_subset_Icc_self).const_mul _
  have he : taylorCut d z = ∫ u in Set.Ioc (0:ℝ) 1, ∑ n ∈ range (385-d), f n u := by
    rw [integral_finsetSum _ hi]
    unfold taylorCut integratedJet f
    simp_rw [integral_const_mul]
  rw [truncated, he, ← integral_sub (finiteDensity_integrable d z) (integrable_finsetSum _ hi)]
  exact unit_integral_bound fun u hu => real_jet_error hd hu hz

theorem Packed.Tree.jet_degree {s : Packed.Tree} {a b : ℕ} (h : s.good a b = true) :
    (Packed.Tree.jet 0 s).natDegree < b := by
  induction s generalizing a b with
  | term i c =>
    simp [Packed.Tree.good] at h
    obtain ⟨ha,hb⟩ := h
    subst a b
    simp only [Packed.Tree.jet, Nat.sub_zero]
    exact lt_of_le_of_lt (natDegree_mul_le) (by simp)
  | node i j k l r ihl ihr =>
    simp [Packed.Tree.good] at h
    obtain ⟨⟨⟨ha,hb⟩,hl⟩,hr⟩ := h
    subst a b
    have H := (ihl hl).trans (Packed.Tree.ordered hr)
    exact lt_of_le_of_lt (natDegree_add_le _ _) (max_lt H (ihr hr))

theorem certified_degree : certifiedPolynomial.natDegree ≤ 384 := by
  have h := Packed.Tree.jet_degree organized
  unfold certifiedPolynomial Packed.Tree.candidate
  refine natDegree_mul_le.trans ?_
  rw [natDegree_C, zero_add]
  omega

def powerWeight (n : ℕ) := (3:ℝ)^n * max 1 ((n:ℝ)^3)
def coefficientError (n : ℕ) :=
  powerWeight n * |realCoefficient n - certifiedPolynomial.coeff n|

def WeightedError : Prop := ∑ n ∈ range 385, coefficientError n ≤ 1/2^140

theorem powerWeight_bound {d : ℕ} (hd : d < 4) {z : ℝ} (hz : |z| ≤ 3) (n : ℕ) :
    |z^n * ((n+d).descFactorial d : ℝ)| ≤ powerWeight (n+d) := by
  rw [abs_mul, abs_pow, abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) ((n+d).descFactorial d))]
  have he := (pow_le_pow_left₀ (abs_nonneg _) hz n).trans
    (pow_le_pow_right₀ (by norm_num) (Nat.le_add_right n d))
  refine mul_le_mul he ?_ (Nat.cast_nonneg _) (by positivity)
  by_cases h : n+d = 0
  · have h' : d = 0 := by omega
    subst d
    simp
  · refine le_trans ?_ (le_max_right _ _)
    exact_mod_cast (Nat.descFactorial_le_pow (n+d) d).trans
      (Nat.pow_le_pow_right (by omega) (by omega : d ≤ 3))

theorem jet_difference (d n : ℕ) (z : ℝ) :
    z^n/n.factorial * integratedJet (n+d) -
      ((derivative^[d]) certifiedPolynomial).coeff n * z^n =
      (z^n*((n+d).descFactorial d : ℝ)) *
        (realCoefficient (n+d) - certifiedPolynomial.coeff (n+d)) := by
  have H := Nat.factorial_mul_descFactorial (show d ≤ n+d by omega)
  rw [Nat.add_sub_cancel] at H
  have h1 : (0:ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  have h2 : (0:ℝ) < (n+d).descFactorial d := by
    have hh : (n+d).descFactorial d ≠ 0 := by
      rw [Ne, Nat.descFactorial_eq_zero_iff_lt]
      omega
    exact_mod_cast Nat.pos_of_ne_zero hh
  rw [coeff_iterate_derivative, nsmul_eq_mul, realCoefficient, ← H, Nat.cast_mul]
  field_simp

theorem rounded_polynomial (h : WeightedError) {d : ℕ} (hd : d < 4)
    {z : ℝ} (hz : |z| ≤ 3) :
    |taylorCut d z - ((derivative^[d]) certifiedPolynomial).eval z| ≤ 1/2^140 := by
  have hdeg : ((derivative^[d]) certifiedPolynomial).natDegree < 385-d :=
    lt_of_le_of_lt (natDegree_iterate_derivative _ _) (by have := certified_degree; omega)
  have he := sum_range_add coefficientError d (385-d)
  rw [show d+(385-d)=385 by omega] at he
  have hn : 0 ≤ ∑ j ∈ range d, coefficientError j := by
    apply sum_nonneg
    intro i _
    unfold coefficientError powerWeight
    positivity
  rw [taylorCut, eval_eq_sum_range' hdeg, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_ h)
  rw [he]
  refine le_trans ?_ (le_add_of_nonneg_left hn)
  refine sum_le_sum fun n _ => ?_
  rw [jet_difference, Nat.add_comm d n, abs_mul]
  exact mul_le_mul_of_nonneg_right (powerWeight_bound hd hz n) (abs_nonneg _)

theorem truncated_error (h : WeightedError) : TruncatedError := by
  intro d hd z hz
  have hz' := abs_le.mpr hz
  exact (abs_sub_le _ (taylorCut d z) _).trans
    (add_le_add (taylor_cutoff hd hz') (rounded_polynomial h hd hz'))

end Susceptibility.Graph
