import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalFieldPowerPresentation
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.FrameLocalRepresentative

/-! # From a residue path to the exclusion of monic powers

The dimension of the original action is prime. A split quotient
may have any dimension at least two. The constant coefficient
determines the precision for testing the quotient action. -/

set_option autoImplicit false
set_option maxHeartbeats 1190000
set_option maxRecDepth 26000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra

open Primes (prime)

open LeanProofs.IPRA.Analysis
open RationalBlockAlgebraDeterminant (isBlockAlgMat isRatField isRatField_comm)
open RationalCharacteristicVariation (blockTranslate subst_blockTranslate
  fieldPowerPresentation fieldPowerPresentation_grid)
open RationalMatrixAlgebra (matEq matMul identityMat integralRect)
open RationalSplitColumn (unitBasisEigenrow rationalEvaluation)

variable {n : ℕ} {Γ : List (Fm PTm n)} {F : PTm 2}
  {p E u h A C d e m b K L X Y i x k B D R : PTm n}

def presentationPrecision (p K C m b h : PTm n) :=
  readPrecision p (blockTranslate K (Foundations.MasterCertificate.entry C zero) m h) (m*h) (b*h) zero

ipra_subst presentationPrecision [subst_readPrecision,subst_blockTranslate,Foundations.MasterCertificate.subst_entry]

theorem quotient_no_fieldPowerPresentation (d e : PTm n)
    (field : Γ ⊢[PRAAx] isRatField E u h) (hh : Γ ⊢[PRAAx] le one h)
    (hb : Γ ⊢[PRAAx] prime b) (ha : Γ ⊢[PRAAx] isBlockAlgMat E u b b h A)
    (mem : Γ ⊢[PRAAx] isBlockAlgMat E u m m h K)
    (hx : Γ ⊢[PRAAx] isBlockAlgMat E u m b h X)
    (act : Γ ⊢[PRAAx] matEq (matMul K X (m*h) (m*h) (b*h))
      (matMul X A (m*h) (b*h) (b*h)) (m*h) (b*h))
    (sec : Γ ⊢[PRAAx] matEq (matMul X Y (m*h) (b*h) (m*h)) (identityMat (m*h)) (m*h) (m*h))
    (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le two m) (hi : Γ ⊢[PRAAx] lt i m)
    (row : Γ ⊢[PRAAx] unitBasisEigenrow p (presentationPrecision p K C m b h) E u h L)
    (iw : Γ ⊢[PRAAx] integralRect p (rationalEvaluation m h u L K) m m)
    (path : Γ ⊢[PRAAx] pathReduction F p m i x k B D R (rationalEvaluation m h u L K)) :
    Γ ⊢[PRAAx] neg (fieldPowerPresentation E u A b h C d e) := by
  ipra_enter [pres] with [field,hh,hb,ha,mem,hx,act,sec,hp,hm,hi,row,iw,path]
  have grid := fieldPowerPresentation_grid hb (isRatField_comm field) pres
  exact (quotient_no_fieldPowerGrid field hh ha grid.andE₁ mem hx act sec hp hm hi row iw path).impE
    grid.andE₂

#print axioms quotient_no_fieldPowerPresentation

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
