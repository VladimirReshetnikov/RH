import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedEvaluationScale
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedEvaluationSylvester
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalActionPrecision
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalResponseClearing

/-! # Integral responses from a resolved splitting at a normalized row

Use the same projector, row and multiplier for every integral X.
The local action V is specified only up to the congruence obtained
after clearing K. The response precision covers both denominators. -/

set_option autoImplicit false
set_option maxHeartbeats 1650000
set_option maxRecDepth 25700

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra


open Primes (prime)
open LeanProofs.IPRA.Analysis
open RationalBlockAlgebraDeterminant (isBlockAlgMat subst_isBlockAlgMat isBlockAlgMat_scale)
open RationalEntryExpansion (cleared subst_cleared)
open RationalMatrixAlgebra
open RationalMatrixScaling (scaleMat subst_scaleMat)
open RationalMatrixValuation (modAt subst_modAt)
open RationalPrimeSplitting (summand subst_summand resolved subst_resolved)
open RationalRadicalConjugacy (responseExp subst_responseExp integral_response)
open RationalSignedInteger (natCode subst_natCode)
open RationalSlicedFrame
open RationalSplitColumn (unitBasisEigenrow subst_unitBasisEigenrow)
open RationalStarAlgebraTraceForm (isCommRatAlg subst_isCommRatAlg)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p k e l E u h L m K t V X : PTm n}

theorem responsePrecision_pos (l e : PTm n) (hk : Γ ⊢[PRAAx] le one k) :
    Γ ⊢[PRAAx] le one (responsePrecision l e k) :=
  le_trans hk (le_trans (le_add_left _ _) (precision_radical l e k))

theorem evaluation_response (hp : Γ ⊢[PRAAx] prime p) (hk : Γ ⊢[PRAAx] le one k)
    (alg : Γ ⊢[PRAAx] isCommRatAlg E u h)
    (row : Γ ⊢[PRAAx] unitBasisEigenrow p (responsePrecision l e k) E u h L)
    (mem : Γ ⊢[PRAAx] isBlockAlgMat E u m m h K)
    (out : Γ ⊢[PRAAx] resolved E u K m h t)
    (ia : Γ ⊢[PRAAx] cleared p e (summand K m h t) (m*h) (m*h))
    (iw : Γ ⊢[PRAAx] cleared p l K (m*h) (m*h))
    (link : Γ ⊢[PRAAx] modAt p (responsePrecision l e k) (scaledEvaluation p l m h u L K)
      (scaleMat (natCode (pw p l)) V m m) m m)
    (ix : Γ ⊢[PRAAx] integralRect p X m m) :
    let A := scaledEvaluation p e m h u L (summand K m h t)
    Γ ⊢[PRAAx] admitsResponse p e k (pw p (responseExp p K m h t)) A V m X := by
  have hi := responsePrecision_pos l e hk
  have ha := isBlockAlgMat_scale (natCode (pw p e)) out.andE₂.andE₁
  have hw := isBlockAlgMat_scale (natCode (pw p l)) mem
  ipra_obtain ⟨iz,hz,rad,eq⟩ := integral_response hp alg mem out ix
  have pair := scaled_radical (natCode (pw p e)) rad
  have za := evaluation_zero_product hp hi alg row iz ia hz pair.andE₂
  have az := evaluation_scalar_product hp hi alg row ia iz ha pair.andE₁
  have exactEq := cleared_equation p e (pw p l) eq
  have localEq := rationalEvaluation_sylvester hp hi alg row ia iw iz ix ha hw hz exactEq
  have int := integral_rationalEvaluation hp row.andE₁ row.andE₂.andE₁ iz
  exact admits_of_response (response_of_cleared hp int link za az localEq)

theorem evaluation_all_responses (hp : Γ ⊢[PRAAx] prime p) (hk : Γ ⊢[PRAAx] le one k)
    (alg : Γ ⊢[PRAAx] isCommRatAlg E u h)
    (row : Γ ⊢[PRAAx] unitBasisEigenrow p (responsePrecision l e k) E u h L)
    (mem : Γ ⊢[PRAAx] isBlockAlgMat E u m m h K)
    (out : Γ ⊢[PRAAx] resolved E u K m h t)
    (ia : Γ ⊢[PRAAx] cleared p e (summand K m h t) (m*h) (m*h))
    (iw : Γ ⊢[PRAAx] cleared p l K (m*h) (m*h))
    (link : Γ ⊢[PRAAx] modAt p (responsePrecision l e k) (scaledEvaluation p l m h u L K)
      (scaleMat (natCode (pw p l)) V m m) m m) :
    let A := scaledEvaluation p e m h u L (summand K m h t)
    Γ ⊢[PRAAx] allResponses p e k (pw p (responseExp p K m h t)) A V m := by
  dsimp only [allResponses]
  ipra_enter [ix] with [hp,hk,alg,row,mem,out,ia,iw,link] using [Fermat.subst_prime,
    subst_isCommRatAlg,subst_unitBasisEigenrow,subst_responsePrecision,subst_isBlockAlgMat,
    subst_resolved,subst_cleared,subst_summand,subst_modAt,subst_scaledEvaluation,
    subst_scaleMat,subst_natCode,subst_ap2,subst_integralRect,subst_admitsResponse,subst_responseExp]
  exact evaluation_response hp hk alg row mem out ia iw link ix

#print axioms responsePrecision_pos
#print axioms evaluation_response
#print axioms evaluation_all_responses

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
