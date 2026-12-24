import IPRADerivations.Analysis.LinearAlgebra.Local.RationalCongruenceRestriction
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalIdealProducts

/-! # Successive column tests for a scaled stabilizer

Start with the full coordinate lattice. At stage j impose divisibility
by C of the coordinates in A of the product with column j of A. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open RationalCosetCode (restriction subst_restriction)
open RationalMatrixAlgebra (identityMat subst_identityMat)
open RationalStarAlgebraTraceForm (colOfMat subst_colOfMat)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def stageStart : PTm 4 := identityMat (var 2)

private def stageStep : PTm 6 :=
  restriction (var 1)
    (idealCoordinates (var 2) (var 3) (var 4) (colOfMat (var 3) (var 0) (var 4)))
    (var 4) (var 5)

def stage (E A d C j : PTm n) :=
  ConciseIPRA.PTm.app (recDef stageStart stageStep) ![j,E,A,d,C]

ipra_subst stage

theorem stage_zero (E A d C : PTm n) :
    Γ ⊢[PRAAx] stage E A d C zero ≐ identityMat d := by
  simpa [stage,stageStart,subst_identityMat] using
    rec_zero_vecCons (Γ := Γ) stageStart stageStep ![E,A,d,C]

theorem stage_succ (E A d C j : PTm n) :
    Γ ⊢[PRAAx] stage E A d C (succ j) ≐
      restriction (stage E A d C j) (idealCoordinates E A d (colOfMat A j d)) d C := by
  simpa [stage,stageStep,subst_restriction,subst_idealCoordinates,subst_colOfMat] using
    rec_succ_vecCons (Γ := Γ) stageStart stageStep j ![E,A,d,C]

#print axioms subst_stage
#print axioms stage_zero
#print axioms stage_succ

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
