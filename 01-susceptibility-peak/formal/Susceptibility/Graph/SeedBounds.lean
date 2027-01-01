module

public import Susceptibility.Graph.Table

/-!
Enclosures for the six starting moments of §5. All integer recurrences
are evaluated by the kernel. The tail estimates here use real analysis.
-/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Susceptibility.Graph.Seeds

def expN (n : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) 1 (fun i a => 3*(i+1)*a+2048^(i+1)) n
def expD (n : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) 1 (fun i a => 3*(i+1)*a) n
def Bn (s n : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) 0 (fun i a => (s+1+6*i)*a + 4096^i) n
def Bd (s n : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) 1 (fun i a => (s+1+6*i)*a) n

def term (n : ℕ) := alpha^n / n.factorial
def trunc (n : ℕ) := ∑ i ∈ Finset.range (n+1), term i

theorem term_pos (n : ℕ) : 0 < term n := by
  unfold term alpha
  positivity

theorem term_succ (n : ℕ) : 3*((n:ℝ)+1)*term (n+1) = 2048*term n := by
  unfold term alpha
  rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, pow_succ]
  field_simp

theorem term_sum : HasSum term (Real.exp alpha) := by
  rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  exact (Real.summable_pow_div_factorial alpha).hasSum

theorem expD_pos (n : ℕ) : 0 < expD n := by
  induction n with
  | zero => exact Nat.zero_lt_one
  | succ n ih =>
    change 0 < 3*(n+1)*expD n
    positivity

theorem Bd_pos (s n : ℕ) : 0 < Bd s n := by
  induction n with
  | zero => exact Nat.zero_lt_one
  | succ n ih =>
    change 0 < (s+1+6*n)*Bd s n
    positivity

theorem trunc_succ (n : ℕ) : trunc (n+1) = trunc n + term (n+1) :=
  Finset.sum_range_succ _ _

theorem exp_bound (n : ℕ) (hn : 3500 ≤ n) :
    Real.exp alpha ∈ Icc (trunc n) (trunc n + term n) := by
  constructor
  · exact term_sum.summable.sum_le_tsum _ (fun j _ => (term_pos j).le) |>.trans_eq
      term_sum.tsum_eq
  · have h : ∀ m ≥ n, trunc m + term m ≤ trunc n + term n := by
      intro m hm
      induction m, hm using Nat.le_induction with
      | base => exact le_rfl
      | succ m hm ih =>
        rw [trunc_succ]
        have hreal : (3500:ℝ) ≤ m := by exact_mod_cast hn.trans hm
        linarith [term_succ m, term_pos (m+1),
          mul_le_mul_of_nonneg_right hreal (term_pos (m+1)).le]
    apply le_of_tendsto term_sum.tendsto_sum_nat
    filter_upwards [eventually_ge_atTop (n+1)] with k hk
    obtain _|k := k
    · omega
    exact (le_add_of_nonneg_right (term_pos k).le).trans (h k (by omega))

theorem exp_formula (n : ℕ) :
    (expD n : ℝ) * term n = 2048^n ∧ (expD n : ℝ) * trunc n = expN n := by
  induction n with
  | zero => norm_num [trunc, term, expD, expN]
  | succ n ih =>
    rw [trunc_succ, show expD (n+1) = 3*(n+1)*expD n from rfl,
      show expN (n+1) = 3*(n+1)*expN n + 2048^(n+1) from rfl]
    push_cast
    have H : 3*((n:ℝ)+1) * expD n * term (n+1) = 2048^(n+1) := by
      rw [mul_right_comm, term_succ, pow_succ, ← ih.1]
      ring
    exact ⟨H, by rw [mul_add, H, mul_assoc, ih.2]⟩

theorem B_formula (s n : ℕ) : (Bd s n : ℝ) * B s =
    (Bn s n : ℝ) + 4096^n * B (s+6*n) := by
  induction n with
  | zero => norm_num [Bd, Bn]
  | succ n ih =>
    rw [show Bd s (n+1) = (s+1+6*n)*Bd s n from rfl,
      show Bn s (n+1) = (s+1+6*n)*Bn s n + 4096^n from rfl,
      show s+6*(n+1) = s+6*n+6 by omega, pow_succ]
    push_cast
    rw [mul_assoc, ih]
    have h := B_step (s+6*n)
    push_cast at h
    linarith [congrArg ((4096:ℝ)^n * ·) h]

theorem exp_bounds (n : ℕ) (hn : 3500 ≤ n) :
    (expD n : ℝ) * Real.exp alpha ∈ Icc (expN n : ℝ) ↑(expN n + 2048^n) := by
  obtain ⟨hl,hu⟩ := exp_bound n hn
  obtain ⟨ht,hs⟩ := exp_formula n
  have hd : 0 ≤ (expD n : ℝ) := by positivity
  push_cast
  rw [← hs, ← ht, ← mul_add]
  exact ⟨mul_le_mul_of_nonneg_left hl hd, mul_le_mul_of_nonneg_left hu hd⟩

theorem B_bounds (s n : ℕ) (hn : 2500 ≤ n) :
    (Bd s n : ℝ) * B s ∈ Icc (Bn s n : ℝ) ↑(Bn s n + 4096^n) := by
  rw [B_formula]
  have h := B_final (s := s+6*n) (by omega)
  push_cast
  exact ⟨le_add_of_nonneg_right (mul_nonneg (by positivity) h.1),
    add_le_add_right (mul_le_of_le_one_right (by positivity) h.2) _⟩

/-- Two integer cross products sufficient to enclose a quotient. -/
def test (a b c d t : ℕ) : Prop := t*b ≤ a ∧ c ≤ (t+2)*d

instance (a b c d t : ℕ) : Decidable (test a b c d t) := by
  unfold test
  infer_instance

theorem enclosure {a b c d t : ℕ} {x y : ℝ} (hy : 0 < y)
    (hyb : y ∈ Icc (d:ℝ) b) (hxb : x*y ∈ Icc (a:ℝ) c) (h : test a b c d t) :
    x ∈ Icc (t:ℝ) (t+2) := by
  obtain ⟨hl,hu⟩ := h
  have hl' : (t:ℝ)*b ≤ a := by exact_mod_cast hl
  have hu' : (c:ℝ) ≤ (t+2)*d := by exact_mod_cast hu
  constructor
  · apply le_of_mul_le_mul_right _ hy
    exact (mul_le_mul_of_nonneg_left hyb.2 (by positivity)).trans (hl'.trans hxb.1)
  · apply le_of_mul_le_mul_right _ hy
    exact hxb.2.trans (hu'.trans (mul_le_mul_of_nonneg_left hyb.1 (by positivity)))

def scale : ℕ := 2^1320

abbrev testE (n t : ℕ) := test (scale*expD n) (expN n + 2048^n) (scale*expD n) (expN n) t
abbrev testM (s k n t : ℕ) :=
  test (scale*expD n*Bn s k) ((expN n+2048^n)*Bd s k)
    (scale*expD n*(Bn s k+4096^k)) (expN n*Bd s k) t

theorem E_of_test {n t : ℕ} (hn : 3500 ≤ n) (h : testE n t) :
    (scale:ℝ) * Real.exp (-alpha) ∈ Icc (t:ℝ) (t+2) := by
  have hd : (0:ℝ) < expD n := by exact_mod_cast expD_pos n
  apply enclosure (mul_pos hd (Real.exp_pos alpha)) (exp_bounds n hn) _ h
  have he := Real.exp_add (-alpha) alpha
  rw [neg_add_cancel, Real.exp_zero] at he
  rw [mul_mul_mul_comm, ← he, mul_one, Nat.cast_mul]
  exact ⟨le_rfl, le_rfl⟩

theorem M_of_test {s k n t : ℕ} (hk : 2500 ≤ k) (hn : 3500 ≤ n) (h : testM s k n t) :
    (scale:ℝ) * M s ∈ Icc (t:ℝ) (t+2) := by
  have hd : (0:ℝ) < expD n := by exact_mod_cast expD_pos n
  have hb : (0:ℝ) < Bd s k := by exact_mod_cast Bd_pos s k
  apply enclosure (mul_pos (mul_pos hd (Real.exp_pos alpha)) hb) _ _ h
  · rw [Nat.cast_mul, Nat.cast_mul]
    exact ⟨mul_le_mul_of_nonneg_right (exp_bounds n hn).1 hb.le,
      mul_le_mul_of_nonneg_right (exp_bounds n hn).2 hb.le⟩
  · rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul,
      show (scale:ℝ) * M s * ((expD n:ℝ)*Real.exp alpha*Bd s k) =
        (scale:ℝ)*expD n*((Bd s k:ℝ)*B s) by unfold B; ring]
    exact ⟨mul_le_mul_of_nonneg_left (B_bounds s k hk).1 (by positivity),
      mul_le_mul_of_nonneg_left (B_bounds s k hk).2 (by positivity)⟩

end Susceptibility.Graph.Seeds
