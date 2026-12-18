import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalReferenceRows

/-! # Projection losses from a character bound and a weighted error

Keep only the weighted norm of the defect in the projection estimate.
A model obtained from exact equivariance or an approximation with
the same error budget can both use the loss theorem. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 6400

namespace LeanProofs.IPRA.Analysis.RationalProjectedEnergy

open_ipra
open GaussianRationalSyntheticBounds (natCode)
open RationalArgmin (rationalLE)
open RationalArithmetic (multiply)
open RationalMatrixAlgebra (identityMat matEq matMul)
open RationalMatrixAverages (weighted weightedDefect)
open RationalMatrixTraceAndProjectors (matSub)
open RationalMetricTraceInequalities (orthProjector rectMetricAdjoint)
open RationalSignedPairing (invariant squares mean meanData)
open RationalSymmetricFactorization (symmetric positivePivots)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Primitive recursive bodies and their parameters for one projection. -/
structure ProjectionData (n : ℕ) where
  coeff : PTm 2
  model : PTm 2
  error : PTm 2
  unitary : PTm 2
  conj : PTm 2
  conjInv : PTm 2
  shift : PTm 2
  shiftInv : PTm 2
  regular : PTm n
  identity : PTm n
  meanSize : PTm n
  subgroupSize : PTm n
  coeffArg : PTm n
  modelArg : PTm n
  errorArg : PTm n
  unitaryArg : PTm n
  conjArg : PTm n
  shiftArg : PTm n
  locate : PTm 2 := var 0
  decode : PTm 2 := var 0
  indexArg : PTm n := zero

def ProjectionData.weightedError (D : ProjectionData n) (U : PTm 2) (G H A m s b N x : PTm n) :=
  smallError H
    (weightedDefect D.coeff U D.model (rectMetricAdjoint G H A m s) A s m N D.coeffArg x D.modelArg) s b

def ProjectionData.estimates (D : ProjectionData n) (U : PTm 2) (G H P A m s b N x : PTm n) :=
  let M := D.regular
  let w := D.coeffArg
  orthProjector G P m ⋏
  matEq (matSub (identityMat m) P m m) (weighted D.coeff U N w x m) m m ⋏
  lt D.identity N ⋏ symmetric M N ⋏ matEq (matMul M M N N N) M N N ⋏
  isRow D.coeff M N D.identity w ⋏
  rationalLE (multiply (natCode (two*pw b (num 8))) (inst2 D.coeff D.identity w)) (natCode one) ⋏
  le one D.meanSize ⋏ invariant D.conj D.conjInv D.coeff N D.meanSize w D.conjArg ⋏
  rationalLE (squares (mean D.conj (character D.model)) N
    (meanData D.meanSize D.conjArg (pairT D.modelArg s))) (natCode (two*(s*s))) ⋏
  D.weightedError U G H A m s b N x

def ProjectionData.reference (D : ProjectionData n) (U : PTm 2) (G H A m s x : PTm n) :=
  referenceRows (RationalSignedPairing.moved D.locate D.error) D.unitary
    (RationalSignedPairing.moved D.locate U) G H A m s D.subgroupSize
    (pairT D.indexArg D.errorArg) D.unitaryArg (pairT D.indexArg x)

theorem ProjectionData.loss {D : ProjectionData n} {U : PTm 2} {G H P A m s b N x : PTm n}
    (gs : Γ ⊢[PRAAx] symmetric G m) (gp : Γ ⊢[PRAAx] positivePivots G m)
    (hs : Γ ⊢[PRAAx] symmetric H s) (hp : Γ ⊢[PRAAx] positivePivots H s)
    (hb : Γ ⊢[PRAAx] le one b)
    (h : Γ ⊢[PRAAx] D.estimates U G H P A m s b N x) :
    Γ ⊢[PRAAx] orthProjector G P m ⋏ discardedBound G H P A m s (pw b (num 4)) (two*s) := by
  unfold estimates at h
  ipra_rcases h as ⟨pr,sum,hi,sym,idem,row,small,hK,inv,chars,err⟩
  exact .andI pr (discarded_of_invariant D.coeff U D.model gs gp hs hp pr hb sum hi sym idem row small
    hK inv chars err)

#print axioms ProjectionData.loss

end LeanProofs.IPRA.Analysis.RationalProjectedEnergy
