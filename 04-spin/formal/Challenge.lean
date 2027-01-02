module

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

/-!
# Specification, written with Mathlib notions only

`Fin (N+1)` indexes the states `|j, m⟩` of a spin `j = N/2`; the index `a` has `m = a - N/2`.
`Jp` is the raising operator: `⟨b+1| Jp |b⟩ = √((b+1)(N-b)) = √(j(j+1) - m(m+1))`.
The hypothesis on `ψ` is Zimba's definition of anticoherence to order `t`: for `k = 1, …, t` the
moment `⟨ψ| (n·J)^k |ψ⟩` has the same value for all real unit vectors `n = (x, y, z)`.
-/

open Matrix Polynomial

/-- A nonzero state of spin `N/2` that is anticoherent to order `t ≥ 1` satisfies
`⌊(t+2)²/4⌋ ≤ N`. -/
theorem spin_bound (N t : ℕ) (hN : 1 ≤ N) (ht : 1 ≤ t)
    (Jx Jy Jz Jp : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ)
    (hz : Jz = Matrix.diagonal fun a : Fin (N + 1) => ((a : ℕ) : ℂ) - (N : ℂ) / 2)
    (hp : Jp = Matrix.of fun a b : Fin (N + 1) =>
      if (a : ℕ) = (b : ℕ) + 1 then ((√((a : ℕ) * ((N : ℝ) - (b : ℕ))) : ℝ) : ℂ) else 0)
    (hx : Jx = (1 / 2 : ℂ) • (Jp + Jpᴴ)) (hy : Jy = (-Complex.I / 2 : ℂ) • (Jp - Jpᴴ))
    (ψ : Fin (N + 1) → ℂ) (hψ : ψ ≠ 0)
    (h : ∀ k ∈ Finset.Icc 1 t, ∃ c : ℂ, ∀ x y z : ℝ, x ^ 2 + y ^ 2 + z ^ 2 = 1 →
      star ψ ⬝ᵥ (((x : ℂ) • Jx + (y : ℂ) • Jy + (z : ℂ) • Jz) ^ k *ᵥ ψ) = c) :
    (t + 2) ^ 2 / 4 ≤ N := by sorry

/-- For spin `N/2` with `N = ⌊(t+2)²/4⌋`, a nonzero state that is anticoherent to order `t` exists
if and only if `t ∈ {1, 2, 3, 5}`. -/
theorem spin_bound_attained_iff (t : ℕ) (ht : 1 ≤ t) (N : ℕ) (hN : N = (t + 2) ^ 2 / 4)
    (Jx Jy Jz Jp : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ)
    (hz : Jz = Matrix.diagonal fun a : Fin (N + 1) => ((a : ℕ) : ℂ) - (N : ℂ) / 2)
    (hp : Jp = Matrix.of fun a b : Fin (N + 1) =>
      if (a : ℕ) = (b : ℕ) + 1 then ((√((a : ℕ) * ((N : ℝ) - (b : ℕ))) : ℝ) : ℂ) else 0)
    (hx : Jx = (1 / 2 : ℂ) • (Jp + Jpᴴ)) (hy : Jy = (-Complex.I / 2 : ℂ) • (Jp - Jpᴴ)) :
    (∃ ψ : Fin (N + 1) → ℂ, ψ ≠ 0 ∧
      ∀ k ∈ Finset.Icc 1 t, ∃ c : ℂ, ∀ x y z : ℝ, x ^ 2 + y ^ 2 + z ^ 2 = 1 →
        star ψ ⬝ᵥ (((x : ℂ) • Jx + (y : ℂ) • Jy + (z : ℂ) • Jz) ^ k *ᵥ ψ) = c) ↔
      t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 5 := by sorry

/-- A state that attains the bound is a rotated copy of the antipodal pair (`t = 1`), of the
regular tetrahedron (`t = 2`), octahedron (`t = 3`) or icosahedron (`t = 5`). Here
`∑ ψ_i / √(i! (N-i)!) Xⁱ` is the Majorana polynomial up to a constant, and `u = α X + β`,
`w = α̅ - β̅ X` with `|α|² + |β|² = 1` is the action of a rotation on the two variables. -/
theorem spin_tight_state (t : ℕ) (ht : 1 ≤ t) (N : ℕ) (hN : N = (t + 2) ^ 2 / 4)
    (Jx Jy Jz Jp : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ)
    (hz : Jz = Matrix.diagonal fun a : Fin (N + 1) => ((a : ℕ) : ℂ) - (N : ℂ) / 2)
    (hp : Jp = Matrix.of fun a b : Fin (N + 1) =>
      if (a : ℕ) = (b : ℕ) + 1 then ((√((a : ℕ) * ((N : ℝ) - (b : ℕ))) : ℝ) : ℂ) else 0)
    (hx : Jx = (1 / 2 : ℂ) • (Jp + Jpᴴ)) (hy : Jy = (-Complex.I / 2 : ℂ) • (Jp - Jpᴴ))
    (ψ : Fin (N + 1) → ℂ) (hψ : ψ ≠ 0)
    (h : ∀ k ∈ Finset.Icc 1 t, ∃ c : ℂ, ∀ x y z : ℝ, x ^ 2 + y ^ 2 + z ^ 2 = 1 →
      star ψ ⬝ᵥ (((x : ℂ) • Jx + (y : ℂ) • Jy + (z : ℂ) • Jz) ^ k *ᵥ ψ) = c) :
    ∃ c α β : ℂ, c ≠ 0 ∧ α * star α + β * star β = 1 ∧ ∃ u w : ℂ[X],
      u = C α * X + C β ∧ w = C (star α) - C (star β) * X ∧ ∀ i : Fin (N + 1),
        ψ i = c * ((√((Nat.factorial i * Nat.factorial (N - i) : ℕ) : ℝ) : ℝ) : ℂ) *
          (if t = 1 then u * w
            else if t = 2 then C (2 * ((√2 : ℝ) : ℂ)) * u * w ^ 3 + u ^ 4
            else if t = 3 then u * w ^ 5 - u ^ 5 * w
            else u * w ^ 11 + 11 * u ^ 6 * w ^ 6 - u ^ 11 * w).coeff i := by sorry

/-- Order `t = j` occurs for spin `j = t ≥ 1` only when `j ∈ {1, 2, 3}`. -/
theorem spin_order_half (t : ℕ) (ht : 1 ≤ t) (N : ℕ) (hN : N = 2 * t)
    (Jx Jy Jz Jp : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ)
    (hz : Jz = Matrix.diagonal fun a : Fin (N + 1) => ((a : ℕ) : ℂ) - (N : ℂ) / 2)
    (hp : Jp = Matrix.of fun a b : Fin (N + 1) =>
      if (a : ℕ) = (b : ℕ) + 1 then ((√((a : ℕ) * ((N : ℝ) - (b : ℕ))) : ℝ) : ℂ) else 0)
    (hx : Jx = (1 / 2 : ℂ) • (Jp + Jpᴴ)) (hy : Jy = (-Complex.I / 2 : ℂ) • (Jp - Jpᴴ)) :
    (∃ ψ : Fin (N + 1) → ℂ, ψ ≠ 0 ∧
      ∀ k ∈ Finset.Icc 1 t, ∃ c : ℂ, ∀ x y z : ℝ, x ^ 2 + y ^ 2 + z ^ 2 = 1 →
        star ψ ⬝ᵥ (((x : ℂ) • Jx + (y : ℂ) • Jy + (z : ℂ) • Jz) ^ k *ᵥ ψ) = c) ↔
      t = 1 ∨ t = 2 ∨ t = 3 := by sorry

/-- Sanity check: the matrices above satisfy the angular momentum relations. -/
theorem spin_relations (N : ℕ)
    (Jz Jp : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ)
    (hz : Jz = Matrix.diagonal fun a : Fin (N + 1) => ((a : ℕ) : ℂ) - (N : ℂ) / 2)
    (hp : Jp = Matrix.of fun a b : Fin (N + 1) =>
      if (a : ℕ) = (b : ℕ) + 1 then ((√((a : ℕ) * ((N : ℝ) - (b : ℕ))) : ℝ) : ℂ) else 0) :
    Jz * Jp - Jp * Jz = Jp ∧ Jp * Jpᴴ - Jpᴴ * Jp = (2 : ℂ) • Jz := by sorry

/-- Equivalent upper bound on the order with the parity rounding included. -/
theorem spin_order_limit (N t : ℕ) (hN : 1 ≤ N) (ht : 1 ≤ t)
    (Jx Jy Jz Jp : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ)
    (hz : Jz = Matrix.diagonal fun a : Fin (N + 1) => ((a : ℕ) : ℂ) - (N : ℂ) / 2)
    (hp : Jp = Matrix.of fun a b : Fin (N + 1) =>
      if (a : ℕ) = (b : ℕ) + 1 then ((√((a : ℕ) * ((N : ℝ) - (b : ℕ))) : ℝ) : ℂ) else 0)
    (hx : Jx = (1 / 2 : ℂ) • (Jp + Jpᴴ)) (hy : Jy = (-Complex.I / 2 : ℂ) • (Jp - Jpᴴ))
    (ψ : Fin (N + 1) → ℂ) (hψ : ψ ≠ 0)
    (h : ∀ k ∈ Finset.Icc 1 t, ∃ c : ℂ, ∀ x y z : ℝ, x ^ 2 + y ^ 2 + z ^ 2 = 1 →
      star ψ ⬝ᵥ (((x : ℂ) • Jx + (y : ℂ) • Jy + (z : ℂ) • Jz) ^ k *ᵥ ψ) = c) :
    (t : ℝ) ≤ √(4 * (N : ℝ) + 1) - 2 := by sorry

/-- At spin t+1/2, achieving order t requires t at most three. -/
theorem spin_floor (N t : ℕ) (hN : N = 2 * t + 1) (ht : 1 ≤ t)
    (Jx Jy Jz Jp : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ)
    (hz : Jz = Matrix.diagonal fun a : Fin (N + 1) => ((a : ℕ) : ℂ) - (N : ℂ) / 2)
    (hp : Jp = Matrix.of fun a b : Fin (N + 1) =>
      if (a : ℕ) = (b : ℕ) + 1 then ((√((a : ℕ) * ((N : ℝ) - (b : ℕ))) : ℝ) : ℂ) else 0)
    (hx : Jx = (1 / 2 : ℂ) • (Jp + Jpᴴ)) (hy : Jy = (-Complex.I / 2 : ℂ) • (Jp - Jpᴴ))
    (ψ : Fin (N + 1) → ℂ) (hψ : ψ ≠ 0)
    (h : ∀ k ∈ Finset.Icc 1 t, ∃ c : ℂ, ∀ x y z : ℝ, x ^ 2 + y ^ 2 + z ^ 2 = 1 →
      star ψ ⬝ᵥ (((x : ℂ) • Jx + (y : ℂ) • Jy + (z : ℂ) • Jz) ^ k *ᵥ ψ) = c) :
    t ≤ 3 := by sorry

/-- The order at spin eight is exactly five at its maximum. -/
theorem spin_eight_max (N t : ℕ) (hN : N = 16)
    (Jx Jy Jz Jp : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ)
    (hz : Jz = Matrix.diagonal fun a : Fin (N + 1) => ((a : ℕ) : ℂ) - (N : ℂ) / 2)
    (hp : Jp = Matrix.of fun a b : Fin (N + 1) =>
      if (a : ℕ) = (b : ℕ) + 1 then ((√((a : ℕ) * ((N : ℝ) - (b : ℕ))) : ℝ) : ℂ) else 0)
    (hx : Jx = (1 / 2 : ℂ) • (Jp + Jpᴴ)) (hy : Jy = (-Complex.I / 2 : ℂ) • (Jp - Jpᴴ)) :
    (∃ ψ : Fin (N + 1) → ℂ, ψ ≠ 0 ∧
      ∀ k ∈ Finset.Icc 1 t, ∃ c : ℂ, ∀ x y z : ℝ, x ^ 2 + y ^ 2 + z ^ 2 = 1 →
        star ψ ⬝ᵥ (((x : ℂ) • Jx + (y : ℂ) • Jy + (z : ℂ) • Jz) ^ k *ᵥ ψ) = c) ↔ t ≤ 5 := by sorry
