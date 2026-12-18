import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalKernelEstimates
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalProjectionCharacter
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalWeightedProjection

/-! # Moment estimates with the projection computed from the coefficients

The coefficient defines a central convolution idempotent. The tests
below involve only the identity coefficient, the model character and
the error family. Both projection matrices are computed. -/

set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 11000

namespace LeanProofs.IPRA.Analysis.RationalProjectedEnergy.ProjectionData

open_ipra
open LeanProofs.IPRA.Combinatorics.FiniteRetraction (embeds)
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded.Simultaneous (total args permutation)
open GaussianRationalSyntheticBounds (natCode)
open RationalArgmin (rationalLE)
open RationalArithmetic (multiply)
open RationalIndependentColumns (isometries)
open RationalMatrixAverages (defectBody defectData)
open RationalMatrixFamilies (mass equivariant)
open RationalMetricTraceInequalities (rectMetricAdjoint)
open RationalSymmetricFactorization (symmetric positivePivots)
open RationalSignedPairing (invariant squares mean meanData)
open Regular (central convolutionIdempotent centralKernel)

variable {n : ℕ} {Γ : List (Fm PTm n)} {G H A m s b x q p d f : PTm n} {U : PTm 2}

def coefficientTests (D : ProjectionData n) (N u b : PTm n) :=
  central D.coeff N u D.coeffArg ⋏ convolutionIdempotent D.coeff N u D.coeffArg ⋏
    rationalLE (multiply (natCode (two*pw b (num 8))) (inst2 D.coeff zero D.coeffArg)) (natCode one)

def modelTests (D : ProjectionData n) (U : PTm 2) (G H A m s b N u x : PTm n) :=
  let M := centralKernel D.coeff N u D.coeffArg
  let w := D.coeffArg
  let J := D.subgroupSize
  le one D.meanSize ⋏ invariant D.conj D.conjInv D.coeff N D.meanSize w D.conjArg ⋏
  rationalLE (squares (mean D.conj (character D.model)) N
    (meanData D.meanSize D.conjArg (pairT D.modelArg s))) (natCode (two*(s*s))) ⋏
  le one J ⋏ embeds D.locate D.decode J N D.indexArg ⋏
  equivariant D.error (defectBody U D.model) D.coeff D.shift D.shiftInv D.unitary D.locate M H s N J
    D.errorArg (defectData (rectMetricAdjoint G H A m s) A s m x D.modelArg) w D.shiftArg D.unitaryArg D.indexArg ⋏
  rationalLE (multiply (natCode (pw b (num 12))) (mass D.error H H s N D.errorArg)) (natCode (J*s))

def weightedTests (D : ProjectionData n) (U : PTm 2) (G H A m s b N x : PTm n) :=
  let w := D.coeffArg
  le one D.meanSize ⋏ invariant D.conj D.conjInv D.coeff N D.meanSize w D.conjArg ⋏
  rationalLE (squares (mean D.conj (character D.model)) N
    (meanData D.meanSize D.conjArg (pairT D.modelArg s))) (natCode (two*(s*s))) ⋏
  D.weightedError U G H A m s b N x

theorem near_of_model {D : ProjectionData n} {U : PTm 2} {G H A m s b N u x : PTm n}
    (gs : Γ ⊢[PRAAx] symmetric G m) (hs : Γ ⊢[PRAAx] symmetric H s)
    (hp : Γ ⊢[PRAAx] positivePivots H s)
    (h : Γ ⊢[PRAAx] D.modelTests U G H A m s b N u x)
    (ref : Γ ⊢[PRAAx] D.reference U G H A m s x) :
    Γ ⊢[PRAAx] nearIdentity (gramOp G H A m s) s b := by
  unfold modelTests at h
  ipra_rcases h as ⟨_,_,_,pos,hj,eq,bound⟩
  exact near_of_copies gs hs hp pos (le_refl _) (reference_copies ref eq)
    (RationalMatrixFamilies.bound_embedded hs hp hs hp pos hj bound)

theorem kernel_of_weighted (D : ProjectionData n)
    (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (iso : Γ ⊢[PRAAx] isometries U G (total q p d f) m x)
    (act : Γ ⊢[PRAAx] leftAction U (permutation false) (permutation true)
      (total q p d f) m x (args q p d f))
    (coef : Γ ⊢[PRAAx] D.coefficientTests (total q p d f) (args q p d f) b)
    (model : Γ ⊢[PRAAx] D.weightedTests U G H A m s b (total q p d f) x) :
    let N := total q p d f
    let u := args q p d f
    let K := D.withKernel N u
    Γ ⊢[PRAAx] K.regularTest N u ⋏ K.estimates U G H (D.goodProjection U m N x) A m s b N x := by
  intro N u K
  unfold coefficientTests at coef
  ipra_rcases coef as ⟨hc,idem,bound⟩
  ipra_rcases D.withKernel_tests hq hp hc idem as ⟨pos,sym,idemp,row⟩
  refine .andI (.andI hc (D.withKernel_model N u)) ?_
  exact .andI (D.good_projector hq hp iso act hc idem) (.andI (D.good_complement U m N x)
    (.andI pos (.andI sym (.andI idemp (.andI row (.andI bound model))))))

theorem kernel_estimates (D : ProjectionData n)
    (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (hs : Γ ⊢[PRAAx] symmetric H s) (hpiv : Γ ⊢[PRAAx] positivePivots H s)
    (iso : Γ ⊢[PRAAx] isometries U G (total q p d f) m x)
    (act : Γ ⊢[PRAAx] leftAction U (permutation false) (permutation true)
      (total q p d f) m x (args q p d f))
    (coef : Γ ⊢[PRAAx] D.coefficientTests (total q p d f) (args q p d f) b)
    (model : Γ ⊢[PRAAx] D.modelTests U G H A m s b (total q p d f) (args q p d f) x) :
    let N := total q p d f
    let u := args q p d f
    let K := D.withKernel N u
    Γ ⊢[PRAAx] K.regularTest N u ⋏ K.estimates U G H (D.goodProjection U m N x) A m s b N x := by
  refine D.kernel_of_weighted hq hp iso act coef ?_
  have reg := D.withKernel_tests hq hp coef.andE₁ coef.andE₂.andE₁
  unfold modelTests at model
  ipra_rcases model as ⟨size,inv,chars,pos,idx,eq,bound⟩
  exact .andI size (.andI inv (.andI chars
    (RationalMatrixFamilies.defect_bound hs hpiv reg.andE₂.andE₁ reg.andE₂.andE₂.andE₁ pos idx eq bound)))

#print axioms near_of_model
#print axioms kernel_of_weighted
#print axioms kernel_estimates

end LeanProofs.IPRA.Analysis.RationalProjectedEnergy.ProjectionData
