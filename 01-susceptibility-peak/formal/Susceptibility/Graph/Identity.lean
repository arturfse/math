module

public import Susceptibility.Graph.Decay
public import Susceptibility.Graph.MassSlope

/-!
The integral third moment. This proof uses only the explicit profile and
the Takács recurrence. No finite graph convergence assumption is needed.
-/

@[expose] public section
noncomputable section
namespace Susceptibility.Graph
open Volterra

theorem third_moment : ThirdMoment := by
  have h : Equation difference :=
    ⟨difference_slope, difference_past, difference_decay⟩
  exact h.third

end Susceptibility.Graph
