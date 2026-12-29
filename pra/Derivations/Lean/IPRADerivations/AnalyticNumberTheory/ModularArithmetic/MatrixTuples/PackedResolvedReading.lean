import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedMonicReading
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedResolvedTest
import IPRADerivations.Analysis.RationalArithmetic.PrimeDivisibility.NaturalAgreement

/-! # Producing a local polynomial from a resolved block operator

A single multiplier clears the entire coefficient column of the
monic relation. Its reading and the stable polynomial built from
the prescribed power traces give an explicit scalar test. Matrices
with the same relation and trace data use exactly the same test. -/

set_option autoImplicit false
set_option maxHeartbeats 1380000
set_option maxRecDepth 26500

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra


open Primes (prime)
open LeanProofs.IPRA.Analysis
open RationalBlockAlgebraDeterminant (isRatField isBlockAlgMat)
open RationalBlockKrylov (scaled_monic_integral)
open RationalCyclicAction (sameTraces)
open RationalDetectingBlock (splitCost)
open RationalLocalInversion (clearMatExp subst_clearMatExp clearMat integralRect_clearMat)
open RationalMatrixAlgebra (integralRect subst_integralRect)
open RationalMatrixHorner (stableDepth companionCoefficients coefficientsIntegral nestingBound)
open RationalMatrixScaling (scaleMat subst_scaleMat)
open RationalMatrixValuation (lowerAt)
open RationalPrimeSplitting (resolved summand coef deg subst_coef subst_deg)
open RationalSignedInteger (natCode subst_natCode)
open RationalSplitColumn (unitBasisEigenrow rationalEvaluation clearMatScale_natCode
  blockReading blockReading_integral)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p a s E u h L m K t U D : PTm n}

def relationScale (p h t : PTm n) :=
  pw p (clearMatExp p (coef t) (deg t*h) (one*h))

def relationArgs (p a m h u L t U D : PTm n) :=
  localSplitArgs blockReading p a (m*h) U D (deg t)
    (scaledReading (natCode (relationScale p h t)) (coef t) (deg t) h u L)

ipra_subst relationScale [subst_ap2,subst_clearMatExp,subst_coef,subst_deg]
ipra_subst relationArgs [subst_localSplitArgs,subst_deg,subst_scaledReading,subst_natCode,
  subst_relationScale,subst_coef]

theorem relationScale_pos (h t : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] le one (relationScale p h t) :=
  Common.one_le_of_pos (Valuation.pw_pos' (Common.pos_of_two_le hp.andE₁) _)

theorem relationScale_integral (h t : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] integralRect p
      (scaleMat (natCode (relationScale p h t)) (coef t) (deg t*h) (one*h)) (deg t*h) (one*h) := by
  have c := integralRect_clearMat p (coef t) (deg t*h) (one*h) hp
  unfold clearMat at c
  ipra_rw [clearMatScale_natCode] at c using [subst_integralRect,subst_scaleMat]
  exact c

theorem resolved_reading (hp : Γ ⊢[PRAAx] prime p)
    (field : Γ ⊢[PRAAx] isRatField E u h)
    (prec : Γ ⊢[PRAAx] le (pieceDepth a + pieceDepth a) s)
    (row : Γ ⊢[PRAAx] unitBasisEigenrow p s E u h L)
    (hm : Γ ⊢[PRAAx] le one (m*h))
    (ik : Γ ⊢[PRAAx] integralRect p K (m*h) (m*h))
    (mem : Γ ⊢[PRAAx] isBlockAlgMat E u m m h K)
    (out : Γ ⊢[PRAAx] resolved E u K m h t)
    (cost : Γ ⊢[PRAAx] le (splitCost p (summand K m h t) m h) a)
    (tr : Γ ⊢[PRAAx] sameTraces U (clearedMonic (relationScale p h t) K m h t) (m*h))
    (high : Γ ⊢[PRAAx] le (stableDepth p (m*h) U) a)
    (dim : Γ ⊢[PRAAx] le m (succ D))
    (large : Γ ⊢[PRAAx] le (nestingBound (pred (m*h)) (deg t)) D) :
    let y := relationArgs p a m h u L t U D
    let V := rationalEvaluation m h u L K
    Γ ⊢[PRAAx] coefficientsIntegral companionCoefficients p D y ⋏
      lt (polynomialChoice companionCoefficients p a m D y V) (shearCandidateSize p a (a+one) m) := by
  have k := le_trans (le_add_right _ _) prec
  have hs := le_trans (pieceDepth_pos a) k
  have ib := RationalPrimeDivisibility.nat_integral p (relationScale p h t) hp
  have ic := relationScale_integral h t hp
  have ia := scaled_monic_integral hp ik ib ic
  have iv := integral_rationalEvaluation hp row.andE₁ row.andE₂.andE₁ ik
  have link := rationalEvaluation_monic hp hs field.andE₁ row ik mem ic ib
  exact resolved_local_test hp field prec row hm (relationScale_pos h t hp) mem out cost ia tr
    high dim large iv (blockReading_integral hp row ib ic) (lowerAt k link)

#print axioms relationScale_pos
#print axioms relationScale_integral
#print axioms resolved_reading

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
