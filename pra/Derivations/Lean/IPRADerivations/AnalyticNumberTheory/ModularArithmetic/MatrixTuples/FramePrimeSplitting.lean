import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalPrimeSplitting
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.FrameLocalRepresentative

/-! # A local path forces a splitting in prime dimension

Start with a nonzero proper invariant subspace of A. The descent
selects one scalar shift before any local precision is requested.
If the corresponding translate were nilpotent, the same power would
vanish on every split quotient. A path on just one quotient excludes
this possibility and leaves a nontrivial commuting projector on A. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 32000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra
open Primes (prime)
open LeanProofs.IPRA.Analysis
open RationalBlockAlgebraDeterminant (isBlockAlgMat isRatField isRatField_comm)
open RationalBlockTriangular (zeroMat)
open RationalCharacteristicVariation (blockTranslate blockTranslate_nilpotent)
open RationalIndependentColumns (idempotent)
open RationalMatrixAlgebra
open RationalPrimeSplitting (invariant_dichotomy resolve resolved)
open RationalSplitColumn (unitBasisEigenrow rationalEvaluation)

variable {n : ℕ} {Γ : List (Fm PTm n)} {F : PTm 2}
  {p E u h A P m d K L X Y i x k B D R : PTm n}

theorem quotient_prime_split (field : Γ ⊢[PRAAx] isRatField E u h)
    (hh : Γ ⊢[PRAAx] le one h) (hd : Γ ⊢[PRAAx] prime d)
    (ha : Γ ⊢[PRAAx] isBlockAlgMat E u d d h A)
    (hP : Γ ⊢[PRAAx] isBlockAlgMat E u d d h P)
    (idem : Γ ⊢[PRAAx] idempotent P (d*h))
    (stable : let b := d*h
      Γ ⊢[PRAAx] matEq (matMul P (matMul A P b b b) b b b) (matMul A P b b b) b b)
    (live : Γ ⊢[PRAAx] neg (matEq P (zeroMat (d*h) (d*h)) (d*h) (d*h)))
    (proper : Γ ⊢[PRAAx] neg (matEq P (identityMat (d*h)) (d*h) (d*h)))
    (mem : Γ ⊢[PRAAx] isBlockAlgMat E u m m h K)
    (hx : Γ ⊢[PRAAx] isBlockAlgMat E u m d h X)
    (act : Γ ⊢[PRAAx] matEq (matMul K X (m*h) (m*h) (d*h))
      (matMul X A (m*h) (d*h) (d*h)) (m*h) (d*h))
    (sec : Γ ⊢[PRAAx] matEq (matMul X Y (m*h) (d*h) (m*h)) (identityMat (m*h)) (m*h) (m*h))
    (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le two m) (hi : Γ ⊢[PRAAx] lt i m)
    (row : let Z := RationalPrimeSplitting.shift h (resolve A P d h)
      let a := readPrecision p (blockTranslate K Z m h) (m*h) (d*h) zero
      Γ ⊢[PRAAx] unitBasisEigenrow p a E u h L)
    (iw : Γ ⊢[PRAAx] integralRect p (rationalEvaluation m h u L K) m m)
    (path : Γ ⊢[PRAAx] pathReduction F p m i x k B D R (rationalEvaluation m h u L K)) :
    Γ ⊢[PRAAx] resolved E u A d h (resolve A P d h) := by
  have out := invariant_dichotomy hh field hd ha hP idem stable live proper
  have alg := isRatField_comm field
  have nz := representative_power_ne_zero (d*h) alg mem out.andE₁ hp hm hi row iw path
  refine .orE out.andE₂ (.botE _ (nz.wk.impE ?_)) Prf.hyp0
  exact blockTranslate_nilpotent alg.wk out.andE₁.wk hx.wk act.wk sec.wk Prf.hyp0

#print axioms quotient_prime_split

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
