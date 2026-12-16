import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFrameBallot
import IPRADerivations.Foundations.BoundedPairMinima

/-! # Class and term minima for a row of marked frames -/

set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalSplitColumn

open_ipra
open GaussianRationalSyntheticBounds (natCode subst_natCode)
open RationalBlockTriangular (matAdd subst_matAdd zeroMat subst_zeroMat)
open RationalLocalInversion (scaleMat subst_scaleMat)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricGram subst_metricGram)

variable {n : ℕ} {Γ : List (Fm PTm n)}

open RationalBlockTriangular (matNeg)
open RationalDeterminantPrimeIntegral (integerMatrix)
open RationalIntegralBlocks (integerRect)
open RationalMatrixTraceAndProjectors (matSub)
open RationalSymmetricFactorization (symmetric positivePivots)
open OrbitMap (padded splitAction)

namespace FrameChoice

open LeanProofs.IPRA.Foundations.BoundedSyntax (preferred preferred_pair holdSecond)

namespace Ballot

variable {q : ℕ} {Δ : List (Fm PTm (q+2))}

def chosen (L : Ballot (q+2)) (K : PTm 2) (N x : PTm q) (idx : PTm (q+1)) :=
  preferred L.leftClass L.rightClass K N x idx ⋏
  preferred L.leftTerm L.rightTerm K N x (var 0)

theorem ranked_of_chosen {L : Ballot (q+2)} {K : PTm 2} {N x : PTm q} {idx : PTm (q+1)}
    (hi : Δ ⊢[PRAAx] lt (var 1) (Syn.shift (Syn.shift N)))
    (hj : Δ ⊢[PRAAx] lt (var 0) (Syn.shift (Syn.shift N)))
    (ki : Δ ⊢[PRAAx] neg (inst2 K (var 1) (Syn.shift (Syn.shift x)) ≐ zero))
    (kj : Δ ⊢[PRAAx] neg (inst2 K (var 0) (Syn.shift (Syn.shift x)) ≐ zero))
    (left : Δ ⊢[PRAAx] Fm.shift (L.chosen K N x idx))
    (right : Δ ⊢[PRAAx] (L.chosen K N x idx).subst holdSecond) :
    Δ ⊢[PRAAx] L.ranked (Syn.shift idx) (Syn.subst holdSecond idx) (var 1) (var 0) := by
  have classes := preferred_pair (A := L.leftClass) (B := L.rightClass)
    (K := K) (x := x) (s := idx) hi hj ki kj left.andE₁ right.andE₁
  exact .andI classes.andE₁ (.andI classes.andE₂
    (preferred_pair (A := L.leftTerm) (B := L.rightTerm)
      (K := K) (x := x) (s := var 0) hi hj ki kj left.andE₂ right.andE₂))

#print axioms ranked_of_chosen

end Ballot

end FrameChoice

end LeanProofs.IPRA.Analysis.RationalSplitColumn
