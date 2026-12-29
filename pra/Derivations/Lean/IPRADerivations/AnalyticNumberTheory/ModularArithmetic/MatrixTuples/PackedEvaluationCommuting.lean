import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedEvaluationResponse
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedProjectorVisibility
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalCommutingPlane
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalProjectionCommutation

/-! # Stability of the evaluated Smith plane

Evaluate the two products of cleared field matrices and then
cancel the action denominator. The resulting commutation forces
the lower left corner to vanish to the precision e+k. -/

set_option autoImplicit false
set_option maxHeartbeats 1320000
set_option maxRecDepth 23500

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra

open Primes (prime)
open LeanProofs.IPRA.Analysis
open RationalBlockAlgebraDeterminant (isRatField isBlockAlgMat isBlockAlgMat_scale)
open RationalBlockMatrices (subMat)
open RationalCyclicAction (commute_scale)
open RationalDetectingBlock (splitCost clear_both)
open RationalEntryExpansion (cleared)
open RationalLocalSmith (smithL smithLinv)
open RationalMatrixAlgebra
open RationalMatrixScaling (scaleMat)
open RationalMatrixValuation
open RationalPrimeSplitting (summand resolved)
open RationalRadicalConjugacy (compress)
open RationalSignedInteger (natCode)
open RationalSlicedFrame
open RationalSmithCut (cut)
open RationalSplitColumn (unitBasisEigenrow readRow inject)
open RationalStarAlgebraTraceForm (isCommRatAlg)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p s k e l E u h L m K P t V : PTm n}

theorem evaluation_commuting (hp : Γ ⊢[PRAAx] prime p) (hs : Γ ⊢[PRAAx] le one s)
    (prec : Γ ⊢[PRAAx] le (l+k) s)
    (alg : Γ ⊢[PRAAx] isCommRatAlg E u h) (row : Γ ⊢[PRAAx] unitBasisEigenrow p s E u h L)
    (mem : Γ ⊢[PRAAx] isBlockAlgMat E u m m h K)
    (ha : Γ ⊢[PRAAx] isBlockAlgMat E u m m h P)
    (comm : Γ ⊢[PRAAx] RationalCyclicAction.commutes K P (m*h))
    (ia : Γ ⊢[PRAAx] cleared p e P (m*h) (m*h))
    (iw : Γ ⊢[PRAAx] cleared p l K (m*h) (m*h))
    (link : Γ ⊢[PRAAx] modAt p s (scaledEvaluation p l m h u L K)
      (scaleMat (natCode (pw p l)) V m m) m m) :
    let A := scaledEvaluation p e m h u L P
    Γ ⊢[PRAAx] modAt p k (matMul A V m m m) (matMul V A m m m) m m := by
  let c := natCode (pw p e)
  let d := natCode (pw p l)
  have aw := rationalEvaluation_mul hp hs alg row ia iw (isBlockAlgMat_scale c ha)
  have wa := rationalEvaluation_mul hp hs alg row iw ia (isBlockAlgMat_scale d mem)
  have eq := commute_scale d (RationalCyclicAction.flip (commute_scale c comm))
  have mid := matMul_congr_left (inject m h u) m (m*h) m
    (matMul_congr_right (readRow m h L) m (m*h) (m*h) eq)
  have localEq := transAt hp (congrAt hp aw (matEq_refl _ _ _) mid) (symmAt hp wa)
  have link' := lowerAt prec link
  exact cancel_intertwining hp (integral_scaledEvaluation hp row ia) link' link' (lowerAt prec localEq)

theorem evaluation_smith_corner (hp : Γ ⊢[PRAAx] prime p) (hk : Γ ⊢[PRAAx] le one k)
    (field : Γ ⊢[PRAAx] isRatField E u h)
    (row : Γ ⊢[PRAAx] unitBasisEigenrow p (responsePrecision l e k) E u h L)
    (mem : Γ ⊢[PRAAx] isBlockAlgMat E u m m h K)
    (out : Γ ⊢[PRAAx] resolved E u K m h t)
    (he : Γ ⊢[PRAAx] le (splitCost p (summand K m h t) m h) e)
    (iw : Γ ⊢[PRAAx] cleared p l K (m*h) (m*h))
    (iv : Γ ⊢[PRAAx] integralRect p V m m)
    (link : Γ ⊢[PRAAx] modAt p (responsePrecision l e k) (scaledEvaluation p l m h u L K)
      (scaleMat (natCode (pw p l)) V m m) m m) :
    let A := scaledEvaluation p e m h u L (summand K m h t)
    let b := cut p A m (e+(e+k))
    let r := monus m b
    let B := subMat (smithLinv p A m m) zero zero m b
    let U := subMat (smithL p A m m) b zero r m
    Γ ⊢[PRAAx] bound p (compress U B V m r b) r b (ZT.ofNat (e+k)) := by
  have ia := (clear_both hp he).andE₁.andE₁
  have a := integral_scaledEvaluation hp row ia
  have hs := responsePrecision_pos l e hk
  ipra_obtain ⟨_,member,sq,comm,live,proper⟩ := out
  have proj := evaluation_projector hp hs field.andE₁ row ia member sq
  have prec := precision_square (Γ := Γ) l e k
  have v := visible_split hp hk (le_trans (le_add_right _ _) prec) field row member live proper he
  have f := smith_plane hp a (lowerAt prec proj) v.andE₁ v.andE₂
  exact commuting_corner hp iv f.andE₂.andE₂
    (evaluation_commuting hp hs (precision_loss l e k) field.andE₁ row mem member comm ia iw link)

#print axioms evaluation_commuting
#print axioms evaluation_smith_corner

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
