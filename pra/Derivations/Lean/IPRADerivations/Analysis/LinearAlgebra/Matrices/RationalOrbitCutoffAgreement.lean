import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalFamilyAgreement
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalOrbitPairBounds

/-! # Transfer the cleared cutoff estimate along equal matrix totals

The two decompositions may have different lengths and parameters.
The conclusion keeps the exceptional list and its original size. -/

set_option autoImplicit false
set_option maxHeartbeats 1350000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.Analysis.RationalProjectedEnergy.OrbitTests

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadResidueCount (subst_total)
open RationalMatrixFamilies
open RationalMetricTraceInequalities (rectMetricAdjoint)
open RationalFiniteSum (subst_denominator)
open RationalClearedSums (subst_params)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {U F V L : PTm 2} {G H A N m s K J y w z R x b I : PTm n}

theorem cutoff_of_agreement
    (same : Γ ⊢[PRAAx] agrees (pieceSum F) (pieceSum V) N (sumData s K w) (sumData s J z) s)
    (bound : Γ ⊢[PRAAx] cutoffBound U V L G H A N m s J y z R x b I) :
    Γ ⊢[PRAAx] cutoffBound U F L G H A N m s K y w R x b I := by
  have gaps := defect_agrees U (rectMetricAdjoint G H A m s) A m y same
  have e := cross_agrees H H gaps gaps
  dsimp only [cutoffBound,scaleOf,squareData,gapData] at bound ⊢
  ipra_rw [e] using [subst_total,subst_denominator,subst_params]
  exact bound

#print axioms cutoff_of_agreement

end LeanProofs.IPRA.Analysis.RationalProjectedEnergy.OrbitTests
