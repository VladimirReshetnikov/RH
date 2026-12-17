import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceProgramAction
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalDualCompatibility

/-! # Compatibility of the two computed sets of trace tests -/

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 21000

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants

open_ipra
open GaussianRationalSyntheticBounds (natCode)
open RationalLocalInversion (scaleMat)
open RationalSelectedTests (correctionRows)
open RationalBlockAlgebraDeterminant (isRatField isBlockAlgMat)
open RationalDeterminantPrimeIntegral (integerMatrix)
open RationalIntegralBlocks (integerBasis integer_basis_trace)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricGram subst_metricGram)
open RationalMetricGraph
open RationalStarAlgebraTraceForm (basisTraceGram basisTraceGram_symmetric isStarAlg traceForm)
open RationalSymmetricFactorization (symmetric positivePivots symmetric_positive_nonzero
  subst_positivePivots)

namespace TraceProgram

variable {n : ℕ} {Γ : List (Fm PTm n)} {p : TraceProgram n} {h N U V : PTm n}

def side (p : TraceProgram n) (x : Side n) (U N h : PTm n) :=
  (p.moving U N h).tested x h

def correction (p : TraceProgram n) (N h : PTm n) :=
  let b := (p.g+one)*h
  correctionRows (scaleMat (natCode N) (reader (p.g*h) h) h b) h b

theorem compatible (hN : Γ ⊢[PRAAx] le one N) (field : Γ ⊢[PRAAx] p.fieldData h)
    (first : Γ ⊢[PRAAx] p.action N h p.U) (second : Γ ⊢[PRAAx] p.action N h V) :
    let X := p.side p.left p.U N h
    let Y := p.side p.right V N h
    Γ ⊢[PRAAx] X.compatible Y (p.metric N h) p.U V (p.correction N h) ((p.g+one)*h) (two*h) := by
  intro X Y
  have x := of_action hN field first
  have y := of_action hN field second
  exact TracePair.compatible (p.moving p.U N h) (p.moving V N h) X Y
    (.eqRefl _) (.eqRefl _) (.eqRefl _) x.andE₁ y.andE₁ x.andE₂.andE₁ y.andE₂.andE₁
    (matEq_refl _ _ _) (matEq_refl _ _ _)

#print axioms compatible

end TraceProgram

end LeanProofs.IPRA.Analysis.PairedDiscriminants
