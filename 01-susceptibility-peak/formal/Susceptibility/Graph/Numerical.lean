module

public import Susceptibility.Graph.RowData

/-!
The final 385 integer comparisons. A common denominator of n! clears
every factor in the coefficient formula. The checks run in small batches
so the kernel can release intermediate expressions between them.
-/

@[expose] public section
noncomputable section
namespace Susceptibility.Graph.Expansion
open Seeds

def leaf (n : ℕ) : Packed.Tree → ℤ :=
  Packed.Tree.rec (fun j a => if j = n then a else 0)
    (fun _ j _ _ _ l r => if n < j then l else r)

def amp (n k : ℕ) : ℤ :=
  ((128^(n-2*k):ℕ):ℤ) * (-8)^k * (↑(fac n / (fac (n-2*k) * fac k)) : ℤ)

def mainTerm (n : ℕ) :=
  total (fun k => amp n k * first (2*(2*n-3*k))) (n/2+1)
def absTotal (n : ℕ) :=
  total (fun k => |amp n k|) (n/2+1)
def target (n : ℕ) : ℤ := (fac n:ℤ) * scale * leaf n Packed.rawData

def passed (n : ℕ) : Bool :=
  decide (((3^n * max 1 (n^3):ℕ):ℤ) *
    (|mainTerm n - target n| + absTotal n * budgetT) ≤ (fac n:ℤ)*2^2488)

def block (a d : ℕ) : Bool :=
  Nat.rec (motive := fun _ => Bool) true (fun i h => h && passed (a+i)) d

def Verified (a b : ℕ) := ∀ n, a ≤ n → n < b → passed n = true

theorem verify_block {a d : ℕ} (h : block a d = true) : Verified a (a+d) := by
  induction d with
  | zero => intro n hn hu; omega
  | succ d ih =>
    change (block a d && passed (a+d)) = true at h
    obtain ⟨hl,hr⟩ := Bool.and_eq_true_iff.mp h
    intro n hn hu
    by_cases h' : n < a+d
    · exact ih hl n hn h'
    · rwa [show n = a+d by omega]

theorem extend {a d : ℕ} (hl : Verified 0 a) (hr : block a d = true) :
    Verified 0 (a+d) := by
  intro n hn hu
  by_cases h : n < a
  · exact hl n hn h
  · exact verify_block hr n (by omega) hu

set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

theorem through16 : Verified 0 16 :=
  verify_block (a := 0) (d := 16) (by decide +kernel)

theorem through32 : Verified 0 32 :=
  extend (d := 16) through16 (by decide +kernel)

theorem through48 : Verified 0 48 :=
  extend (d := 16) through32 (by decide +kernel)

theorem through64 : Verified 0 64 :=
  extend (d := 16) through48 (by decide +kernel)

theorem through80 : Verified 0 80 :=
  extend (d := 16) through64 (by decide +kernel)

theorem through96 : Verified 0 96 :=
  extend (d := 16) through80 (by decide +kernel)

theorem through112 : Verified 0 112 :=
  extend (d := 16) through96 (by decide +kernel)

theorem through128 : Verified 0 128 :=
  extend (d := 16) through112 (by decide +kernel)

theorem through144 : Verified 0 144 :=
  extend (d := 16) through128 (by decide +kernel)

theorem through160 : Verified 0 160 :=
  extend (d := 16) through144 (by decide +kernel)

theorem through176 : Verified 0 176 :=
  extend (d := 16) through160 (by decide +kernel)

theorem through192 : Verified 0 192 :=
  extend (d := 16) through176 (by decide +kernel)

theorem through208 : Verified 0 208 :=
  extend (d := 16) through192 (by decide +kernel)

theorem through224 : Verified 0 224 :=
  extend (d := 16) through208 (by decide +kernel)

theorem through240 : Verified 0 240 :=
  extend (d := 16) through224 (by decide +kernel)

theorem through256 : Verified 0 256 :=
  extend (d := 16) through240 (by decide +kernel)

theorem through272 : Verified 0 272 :=
  extend (d := 16) through256 (by decide +kernel)

theorem through288 : Verified 0 288 :=
  extend (d := 16) through272 (by decide +kernel)

theorem through304 : Verified 0 304 :=
  extend (d := 16) through288 (by decide +kernel)

theorem through320 : Verified 0 320 :=
  extend (d := 16) through304 (by decide +kernel)

theorem through336 : Verified 0 336 :=
  extend (d := 16) through320 (by decide +kernel)

theorem through352 : Verified 0 352 :=
  extend (d := 16) through336 (by decide +kernel)

theorem through368 : Verified 0 368 :=
  extend (d := 16) through352 (by decide +kernel)

theorem through385 : Verified 0 385 :=
  extend (d := 17) through368 (by decide +kernel)

end Susceptibility.Graph.Expansion
