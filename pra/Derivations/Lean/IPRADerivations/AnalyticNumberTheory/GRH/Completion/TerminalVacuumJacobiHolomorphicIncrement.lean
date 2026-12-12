import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiGaugeCoordinates

/-! The shifted damped holomorphic mode has an affine exponent in the
complex chart. The constant quadratic band damping disappears from
coordinate differences. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiHolomorphicIncrement

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GapDecision (zabs)
open TerminalVacuumJacobiGaugeCoordinates (base holomorphicIndex radialSquare radial_split)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Only the vertical displacement contributes to the real exponent.
This identity uses the compact-band hypotheses on both observations. -/
theorem radial_increment (N H : PTm n) (b v i : ZT n)
    (hb : Γ ⊢[PRAAx] le (zabs b) H) (hLate : Γ ⊢[PRAAx] le (zabs (b+v)) H) :
    Γ ⊢[PRAAx] ZT.eq
      (ZT.ofNat (radialSquare N H (b+v) i)-ZT.ofNat (radialSquare N H b i))
      (ZT.ofNat (num 4)*base N i*v) := by
  have early := ZT.toZ_eq (radial_split N H b i hb)
  have later := ZT.toZ_eq (radial_split N H (b+v) i hLate)
  ipra_lc later-early

/-- The phase increment depends on the real displacement of
the complex chart, whose horizontal and vertical coordinates contribute
in the ratio two to one. -/
theorem phase_increment (N : PTm n) (a b u v i : ZT n) :
    Γ ⊢[PRAAx] ZT.eq (holomorphicIndex N (a+u) (b+v) i-holomorphicIndex N a b i)
      (ZT.ofNat (num 4)*base N i*(ZT.ofNat two*u+v)) := by
  ipra_lc [holomorphicIndex,base]

#print axioms radial_increment
#print axioms phase_increment

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiHolomorphicIncrement
