module

public import Susceptibility.Graph.Absolute

/-!
A balanced form of homogeneous Horner evaluation. Each node represents
the coefficient indices [i,k), split at j. The same integer leaves
serve all derivative orders, points and interval tests.
-/

@[expose] public section
noncomputable section
open Polynomial
namespace Susceptibility.Graph.Packed

-- This symbolic tree only needs the kernel recursor. Omit the
-- optional compiled constructor index and size functions.
set_option genCtorIdx false in
set_option genSizeOf false in
inductive Tree where
  | term (index : ℕ) (val : ℤ)
  | node (i j k : ℕ) (l r : Tree)

namespace Tree

def good : Tree → ℕ → ℕ → Bool :=
  Tree.rec (fun i _ a b => (a == i) && (b == i+1))
    (fun i j k _ _ l r a b => (a == i) && (b == k) && l i j && r j k)

def jet (d : ℕ) : Tree → Polynomial ℝ :=
  Tree.rec (fun i a => C ((a : ℝ) * (i.descFactorial d : ℝ)) * X^(i-d))
    (fun _ _ _ _ _ l r => l + r)

def hom {R : Type} [CommRing R] (f : ℤ → ℤ) (d : ℕ) (u v : R) : Tree → R :=
  Tree.rec (fun i a => ((f a * i.descFactorial d : ℤ) : R))
    (fun i j k _ _ l r => l * v^((k-d)-(j-d)) + u^((j-d)-(i-d)) * r)

theorem ordered {s : Tree} {a b : ℕ} (h : s.good a b = true) : a < b := by
  induction s generalizing a b with
  | term i c => simp [good] at h; omega
  | node i j k l r ihl ihr =>
    simp [good] at h
    obtain ⟨⟨⟨ha,hb⟩,hl⟩,hr⟩ := h
    subst a b
    exact (ihl hl).trans (ihr hr)

theorem jet_derivative (d : ℕ) (s : Tree) : (jet d s).derivative = jet (d+1) s := by
  induction s with
  | term i a =>
    simp only [jet, derivative_C_mul, derivative_X_pow, Nat.descFactorial_succ,
      ← Nat.sub_sub, Nat.cast_mul, ← mul_assoc, ← map_mul]
    congr 2
    ring
  | node i j k l r ihl ihr =>
    simp only [jet, map_add] at *
    rw [ihl, ihr]

theorem bound {p q : Polynomial ℤ} {m n : ℤ} (hp : Bound p m) (hq : Bound q n)
    (d : ℕ) (s : Tree) : Bound (hom id d p q s) (hom (fun a => |a|) d m n s) := by
  induction s with
  | term i a =>
    simp only [hom, id_eq, Int.cast_id]
    simpa [abs_mul] using Bound.int (a * i.descFactorial d)
  | node i j k l r ihl ihr =>
    exact (ihl.mul (hq.pow _)).add ((hp.pow _).mul ihr)

theorem hom_map {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    (d : ℕ) (u v : R) (s : Tree) :
    f (hom id d u v s) = hom id d (f u) (f v) s := by
  induction s with
  | term i a => simp [hom]
  | node i j k l r ihl ihr =>
    simp only [hom, map_mul, map_add, map_pow] at *
    rw [ihl, ihr]

theorem hom_eq {s : Tree} {a b : ℕ} (h : s.good a b = true) (d : ℕ) (x v : ℝ) :
    v * (x*v)^(a-d) * hom id d (x*v) v s = v^(b-d) * (jet d s).eval x := by
  induction s generalizing a b with
  | term i c =>
    simp [good] at h
    obtain ⟨ha,hb⟩ := h
    subst a b
    by_cases hi : i < d
    · simp [hom, jet, Nat.descFactorial_eq_zero_iff_lt.mpr hi]
    · simp only [hom, jet, id_eq, eval_mul, eval_C, eval_pow, eval_X, Int.cast_mul,
        Int.cast_natCast, mul_pow, show i+1-d = i-d+1 by omega, pow_succ]
      ring
  | node i j k l r ihl ihr =>
    simp [good] at h
    obtain ⟨⟨⟨ha,hb⟩,hl⟩,hr⟩ := h
    subst a b
    have hij := ordered hl
    have hjk := ordered hr
    specialize ihl hl
    specialize ihr hr
    simp only [hom, jet, eval_add]
    calc
      _ = (v * (x*v)^(i-d) * hom id d (x*v) v l) * v^((k-d)-(j-d))
          + v * ((x*v)^(i-d) * (x*v)^((j-d)-(i-d))) * hom id d (x*v) v r := by
        unfold hom
        ring
      _ = _ := by
        rw [← pow_add, show i-d+(j-d-(i-d)) = j-d by omega, ihr, ihl]
        rw [mul_right_comm _ _ (v^_), ← pow_add, show j-d+(k-d-(j-d)) = k-d by omega]
        unfold jet
        ring

def candidate (s : Tree) := C ((2^1320 : ℝ)⁻¹) * jet 0 s

theorem candidate_deriv (s : Tree) (d : ℕ) :
    (derivative^[d]) (candidate s) = C ((2^1320 : ℝ)⁻¹) * jet d s := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [Function.iterate_succ_apply', ih, derivative_C_mul, jet_derivative]

theorem hom_candidate {s : Tree} (h : s.good 0 385 = true) {d : ℕ} (hd : d ≤ 384)
    {u v : ℝ} (hv : 0 < v) :
    hom id d u v s = (2^1320 : ℝ) * v^(384-d) *
      ((derivative^[d]) (candidate s)).eval (u/v) := by
  have H := hom_eq h d (u/v) v
  rw [Nat.zero_sub, pow_zero, mul_one, div_mul_cancel₀ _ hv.ne',
    show 385-d = 384-d+1 by omega, pow_succ'] at H
  rw [candidate_deriv, eval_mul, eval_C]
  rw [mul_assoc] at H
  rw [mul_left_cancel₀ hv.ne' H]
  field_simp

end Tree
end Susceptibility.Graph.Packed
