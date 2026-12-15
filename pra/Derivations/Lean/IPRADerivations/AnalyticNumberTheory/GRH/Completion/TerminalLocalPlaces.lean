import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLocalPower
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalOrbitCeiling
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalDeterminantLocalTest

/-! Re-export RationalDeterminantLocalTest for the determinant argument. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLocalPlaces

export LeanProofs.IPRA.Analysis.RationalDeterminantLocalTest
  (active of_integral of_active row sparse bound signed)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLocalPlaces

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalOrbitCeiling.Data

open_ipra
open LeanProofs.IPRA.Analysis.RationalMonicScalarNorm (multiplicationMatrix)

variable {Γ : List (Fm PTm 1)}

def localTests (z : Data) :=
  TerminalLocalPlaces.sparse (multiplicationMatrix z.F z.G z.degree) z.degree z.caps z.cutoff z.power

theorem places_of_tests (z : Data) (full : Γ ⊢[PRAAx] z.full) (tests : Γ ⊢[PRAAx] z.localTests) :
    Γ ⊢[PRAAx] z.places :=
  TerminalLocalPlaces.signed _ _ _ _ _ (z.nonzero_of_full full) tests

#print axioms places_of_tests

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalOrbitCeiling.Data
