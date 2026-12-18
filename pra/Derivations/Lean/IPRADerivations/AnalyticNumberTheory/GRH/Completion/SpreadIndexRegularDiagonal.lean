import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalSpanOrbit
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexRegularProjection

/-! # Check the second moment before passing to the selected basis

In the original coordinates the group acts by permutations of rows,
even if the selected basis is far from orthogonal. -/

set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 16000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedIndex.RegularProjection

open_ipra
open LeanProofs.IPRA.Analysis
open NearRowsCofinal (cutoffCoordinate)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open RationalMatrixAlgebra (matMul matEq identityMat)
open RationalProjectedEnergy (singleBound)
open RationalProjectedEnergy.Regular (Span)
open TerminalJoinNearBound (base)

variable {Γ : List (Fm PTm 1)} (a : RegularProjection) (S : Inputs) (t : PTm 1)

def ambientBound (B : PTm 1) :=
  let e := a.span
  singleBound Span.columnActions (identityMat e.rows) a.H B e.N e.rows a.width a.columns
    (base S cutoffCoordinate t) e.columnActionCode

theorem diagonal_of_columns {B : PTm 1}
    (hq : Γ ⊢[PRAAx] le two a.span.q) (hp : Γ ⊢[PRAAx] le two a.span.p)
    (pair : Γ ⊢[PRAAx] a.moments S t)
    (cols : Γ ⊢[PRAAx] matEq (matMul a.span.basis a.normalized a.span.rows a.span.target a.width)
      B a.span.rows a.width)
    (bound : Γ ⊢[PRAAx] a.ambientBound S t B) :
    Γ ⊢[PRAAx] a.diagonal S t :=
  a.span.singleBound_of_columns hq hp pair.andE₁ pair.andE₂.andE₁ cols bound

#print axioms diagonal_of_columns

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedIndex.RegularProjection
