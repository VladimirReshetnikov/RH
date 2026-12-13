import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiNamedDerivative
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiInteriorNeighborhood

/-! The named Jacobi divided difference converges at each chart
interior point, with a computed physical neighborhood and one shared
lower bound on the two independent observation indices. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiInteriorDerivative

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GapDecision (zabs)
open GaussianCoefficientNameBounds (unit)
open GaussianRationalMetric (distanceBounded)
open TerminalVacuumJacobiInteriorNeighborhood (radiusBits)
open TerminalVacuumJacobiNamedDerivative (quotientBits derivativeBits quotient_at)
open TerminalVacuumJacobiSignedGeometry (size)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def precisionFloor (N d t : PTm n) (u v : ZT n) :=
  quotientBits N d t u v+derivativeBits t

/-- At an interior chart point there is no separate endpoint-band
obligation or agreement requirement on the native observations. -/
theorem quotient_at_interior (N d H B t k l : PTm n) (a b u v : ZT n)
    (hN : Γ ⊢[PRAAx] le one N) (hd : Γ ⊢[PRAAx] le (num 5) d)
    (inside : Γ ⊢[PRAAx] lt (zabs b) H) (band : Γ ⊢[PRAAx] le (zabs b) (N*B))
    (step : Γ ⊢[PRAAx] le one (size u v))
    (small : Γ ⊢[PRAAx] le (unit (radiusBits N d H B t b)*size u v) N)
    (hk : Γ ⊢[PRAAx] le (precisionFloor N d t u v) k)
    (hl : Γ ⊢[PRAAx] le (precisionFloor N d t u v) l) :
    Γ ⊢[PRAAx] distanceBounded
      (ap2 TerminalVacuumJacobiQuotientName.nameF k (TerminalVacuumJacobiQuotientName.nameData N d H a b u v))
      (ap2 TerminalVacuumJacobiDerivativeName.nameF l (TerminalVacuumJacobiDerivativeName.data N d H B a b))
      one (unit t) := by
  have pay := TerminalVacuumJacobiInteriorNeighborhood.paid N d H B t b u v inside small
  exact quotient_at N d H B t k l a b u v hN hd step pay.andE₁ (le_of_lt inside) pay.andE₂ band
    (le_trans (le_add_right _ _) hk) (le_trans (le_add_left _ _) hl)

#print axioms quotient_at_interior

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiInteriorDerivative
