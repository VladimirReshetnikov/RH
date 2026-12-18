import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalReferenceRows

/-! # One restricted moment supplies two estimates for selection

The group action U, enumeration size N and action parameter x are
shared with the full orbit. The two projections may use different
models, regular projectors, index permutations and cutoffs. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 6400

namespace LeanProofs.IPRA.Analysis.RationalProjectedEnergy

open_ipra
open LeanProofs.IPRA.Combinatorics.FiniteRetraction (embeds)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matSub subst_matSub matMul_sub_right matSub_congr_matEq)
open RationalMetricTraceInequalities (isMetricIsometry subst_isMetricIsometry
  matTrace_selfAdjoint_sq_eq_hsNormSq selfAdjoint_mul_adjoint_left selfAdjoint_id selfAdjoint_sub
  rectMetricAdjoint subst_rectMetricAdjoint)
open RationalMatrixFamilies (mass repeated_bound repeated_of_copies copies)
open RationalSymmetricFactorization (symmetric positivePivots symmetric_positive_nonzero)
open RationalArgmin (rationalLE rationalLE_congr)
open RationalArithmetic (multiply)
open RationalAlgebra (multiply_congr)
open GaussianRationalSyntheticBounds (natCode)

variable {n : ℕ} {Γ : List (Fm PTm n)}
open RationalMatrixFamilies (equivariant equivariant_at subst_equivariant)
open RationalMatrixAverages (defectBody defectData weighted)
open RationalMetricTraceInequalities (orthProjector)
open RationalSignedPairing (invariant squares mean meanData)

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

def ProjectionData.estimates (D : ProjectionData n) (U : PTm 2) (G H P A m s b N x : PTm n) :=
  let M := D.regular
  let w := D.coeffArg
  let J := D.subgroupSize
  orthProjector G P m ⋏
  matEq (matSub (identityMat m) P m m) (weighted D.coeff U N w x m) m m ⋏
  lt D.identity N ⋏ symmetric M N ⋏ matEq (matMul M M N N N) M N N ⋏
  isRow D.coeff M N D.identity w ⋏
  rationalLE (multiply (natCode (two*pw b (num 8))) (inst2 D.coeff D.identity w)) (natCode one) ⋏
  le one D.meanSize ⋏ invariant D.conj D.conjInv D.coeff N D.meanSize w D.conjArg ⋏
  rationalLE (squares (mean D.conj (character D.model)) N
    (meanData D.meanSize D.conjArg (pairT D.modelArg s))) (natCode (two*(s*s))) ⋏
  le one J ⋏ embeds D.locate D.decode J N D.indexArg ⋏
  equivariant D.error (defectBody U D.model) D.coeff D.shift D.shiftInv D.unitary D.locate M H s N J
    D.errorArg (defectData (rectMetricAdjoint G H A m s) A s m x D.modelArg) w D.shiftArg D.unitaryArg D.indexArg ⋏
  rationalLE (multiply (natCode (pw b (num 12))) (mass D.error H H s N D.errorArg)) (natCode (J*s))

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
  ipra_rcases h as ⟨pr,sum,hi,sym,idem,row,small,hK,inv,chars,pos,hj,eq,bound⟩
  exact .andI pr (discarded_of_moments D.coeff U D.model gs gp hs hp pr hb sum hi sym idem row small
    hK inv chars pos hj eq bound)

theorem ProjectionData.near {D : ProjectionData n} {U : PTm 2} {G H P A m s b N x : PTm n}
    (gs : Γ ⊢[PRAAx] symmetric G m) (hs : Γ ⊢[PRAAx] symmetric H s)
    (hp : Γ ⊢[PRAAx] positivePivots H s)
    (h : Γ ⊢[PRAAx] D.estimates U G H P A m s b N x)
    (ref : Γ ⊢[PRAAx] D.reference U G H A m s x) :
    Γ ⊢[PRAAx] nearIdentity (gramOp G H A m s) s b := by
  unfold estimates at h
  ipra_rcases h as ⟨_,_,_,_,_,_,_,_,_,_,pos,hj,eq,bound⟩
  exact near_of_copies gs hs hp pos (le_refl _) (reference_copies ref eq)
    (RationalMatrixFamilies.bound_embedded hs hp hs hp pos hj bound)

#print axioms ProjectionData.loss
#print axioms ProjectionData.near

end LeanProofs.IPRA.Analysis.RationalProjectedEnergy
