module

public import AC.Classify
public import AC.Floor
public import AC.Eight

@[expose] public section

/-!
# The statements of `Challenge.lean`, proved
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
    (t + 2) ^ 2 / 4 ≤ N := by
  subst hz hp hx hy
  exact AC.anticoherent_bound hN ht
    ⟨hψ, fun k h1 h2 => h k (Finset.mem_Icc.mpr ⟨h1, h2⟩)⟩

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
      t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 5 := by
  subst hN hz hp hx hy
  rw [← AC.tight_iff ht]
  constructor
  · rintro ⟨ψ, hψ, h⟩
    exact ⟨ψ, hψ, fun k h1 h2 => h k (Finset.mem_Icc.mpr ⟨h1, h2⟩)⟩
  · rintro ⟨ψ, hψ, h⟩
    exact ⟨ψ, hψ, fun k hk => h k (Finset.mem_Icc.mp hk).1 (Finset.mem_Icc.mp hk).2⟩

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
            else u * w ^ 11 + 11 * u ^ 6 * w ^ 6 - u ^ 11 * w).coeff i := by
  subst hN hz hp hx hy
  obtain ⟨c, α, β, hc, hu, hi⟩ := AC.tight_unique ht
    ⟨hψ, fun k h1 h2 => h k (Finset.mem_Icc.mpr ⟨h1, h2⟩)⟩
  exact ⟨c, α, β, hc, hu, _, _, rfl, rfl, hi⟩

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
      t = 1 ∨ t = 2 ∨ t = 3 := by
  subst hN hz hp hx hy
  rw [← AC.half_iff ht]
  constructor
  · rintro ⟨ψ, hψ, h⟩
    exact ⟨ψ, hψ, fun k h1 h2 => h k (Finset.mem_Icc.mpr ⟨h1, h2⟩)⟩
  · rintro ⟨ψ, hψ, h⟩
    exact ⟨ψ, hψ, fun k hk => h k (Finset.mem_Icc.mp hk).1 (Finset.mem_Icc.mp hk).2⟩

/-- Sanity check: the matrices above satisfy the angular momentum relations. -/
theorem spin_relations (N : ℕ)
    (Jz Jp : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ)
    (hz : Jz = Matrix.diagonal fun a : Fin (N + 1) => ((a : ℕ) : ℂ) - (N : ℂ) / 2)
    (hp : Jp = Matrix.of fun a b : Fin (N + 1) =>
      if (a : ℕ) = (b : ℕ) + 1 then ((√((a : ℕ) * ((N : ℝ) - (b : ℕ))) : ℝ) : ℂ) else 0) :
    Jz * Jp - Jp * Jz = Jp ∧ Jp * Jpᴴ - Jpᴴ * Jp = (2 : ℂ) • Jz := by
  subst hz hp
  exact ⟨AC.comm_Jz_Jp N, AC.comm_Jp_Jm N⟩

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
    (t : ℝ) ≤ √(4 * (N : ℝ) + 1) - 2 := by
  have hm := spin_bound N t hN ht Jx Jy Jz Jp hz hp hx hy ψ hψ h
  have hsq : (t + 2) ^ 2 ≤ 4 * N + 1 := by
    rcases Nat.even_or_odd' t with ⟨s, rfl | rfl⟩
    · have h0 : (2 * s + 2) ^ 2 = 4 * ((s + 1) ^ 2) := by ring
      omega
    · have h0 : (2 * s + 1 + 2) ^ 2 = 4 * ((s + 1) * (s + 2)) + 1 := by ring
      omega
  rw [le_sub_iff_add_le]
  apply Real.le_sqrt (by positivity) (by positivity) |>.mpr
  exact_mod_cast hsq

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
    t ≤ 3 := by
  subst hN hz hp hx hy
  exact AC.floor_order ht (ψ := ψ)
    ⟨hψ, fun k h1 h2 => h k (Finset.mem_Icc.mpr ⟨h1, h2⟩)⟩

/-- The order at spin eight is exactly five at its maximum. -/
theorem spin_eight_max (N t : ℕ) (hN : N = 16)
    (Jx Jy Jz Jp : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ)
    (hz : Jz = Matrix.diagonal fun a : Fin (N + 1) => ((a : ℕ) : ℂ) - (N : ℂ) / 2)
    (hp : Jp = Matrix.of fun a b : Fin (N + 1) =>
      if (a : ℕ) = (b : ℕ) + 1 then ((√((a : ℕ) * ((N : ℝ) - (b : ℕ))) : ℝ) : ℂ) else 0)
    (hx : Jx = (1 / 2 : ℂ) • (Jp + Jpᴴ)) (hy : Jy = (-Complex.I / 2 : ℂ) • (Jp - Jpᴴ)) :
    (∃ ψ : Fin (N + 1) → ℂ, ψ ≠ 0 ∧
      ∀ k ∈ Finset.Icc 1 t, ∃ c : ℂ, ∀ x y z : ℝ, x ^ 2 + y ^ 2 + z ^ 2 = 1 →
        star ψ ⬝ᵥ (((x : ℂ) • Jx + (y : ℂ) • Jy + (z : ℂ) • Jz) ^ k *ᵥ ψ) = c) ↔ t ≤ 5 := by
  subst hN hz hp hx hy
  constructor
  · rintro ⟨ψ, hψ, h⟩
    exact AC.spin_eight_ceiling t (ψ := ψ)
      ⟨hψ, fun k h1 h2 => h k (Finset.mem_Icc.mpr ⟨h1, h2⟩)⟩
  · intro ht
    obtain ⟨ψ, hψ, h⟩ := AC.spin_eight_witness
    exact ⟨ψ, hψ, fun k hk => h k (Finset.mem_Icc.mp hk).1 ((Finset.mem_Icc.mp hk).2.trans ht)⟩
