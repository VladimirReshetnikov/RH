import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalApproximateMoments
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalRotationAllowance

/-! # Check projected and Gram errors by computing the cost of the sampled rotations

The matrices stored in the unitary field are comparison matrices.
They need not act by exact isometries. Their distortion and the
discrepancies of their translates both enter the cost. -/

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 23000

namespace LeanProofs.IPRA.Analysis.RationalProjectedEnergy.ProjectionData

open_ipra
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded.Simultaneous (total args)
open GaussianRationalSyntheticBounds (natCode)
open RationalArgmin (rationalLE)
open RationalArithmetic (multiply)
open RationalMatrixAlgebra (identityMat)
open RationalMatrixAverages (weightedDefect)
open RationalMatrixFamilies (rotationCost averageLower_of_rotations)
open RationalMatrixTraceAndProjectors (matSub)
open RationalMetricTraceInequalities (rectMetricAdjoint)
open RationalSymmetricFactorization (symmetric positivePivots)
open Regular (centralKernel)

variable {n : ℕ} {Γ : List (Fm PTm n)} {U : PTm 2}
  {G H M A Y m s b N x q p d f : PTm n}

def cost (D : ProjectionData n) (H M Y s N : PTm n) :=
  rotationCost D.error D.locate D.unitary H H M Y s N D.subgroupSize D.errorArg D.indexArg D.unitaryArg

def costBound (D : ProjectionData n) (H M Y s b N : PTm n) :=
  rationalLE (multiply (natCode (pw b (num 30))) (D.cost H M Y s N)) (natCode (D.subgroupSize*s))

theorem compare_of_cost (D : ProjectionData n)
    (hs : Γ ⊢[PRAAx] symmetric H s) (hp : Γ ⊢[PRAAx] positivePivots H s)
    (h : Γ ⊢[PRAAx] D.costBound H M Y s b N) :
    Γ ⊢[PRAAx] D.comparison H M Y s b N (D.cost H M Y s N) :=
  .andI (averageLower_of_rotations _ _ _ M Y N _ _ _ _ hs hp hs hp) h

def gramCost (D : ProjectionData n) (G H A m s b N : PTm n) :=
  D.costBound H (identityMat N) (matSub (gramOp G H A m s) (identityMat s) s s) s b N

def defectCost (D : ProjectionData n) (U : PTm 2) (G H A m s b N u x : PTm n) :=
  let M := centralKernel D.coeff N u D.coeffArg
  let Y := weightedDefect D.coeff U D.model (rectMetricAdjoint G H A m s) A s m N D.coeffArg x D.modelArg
  D.costBound H M Y s b N

theorem gram_of_cost (D : ProjectionData n)
    (gs : Γ ⊢[PRAAx] symmetric G m) (hs : Γ ⊢[PRAAx] symmetric H s)
    (hp : Γ ⊢[PRAAx] positivePivots H s) (hb : Γ ⊢[PRAAx] le two b)
    (raw : Γ ⊢[PRAAx] D.sampleBudget H s b N)
    (h : Γ ⊢[PRAAx] D.gramCost G H A m s b N) :
    Γ ⊢[PRAAx] nearIdentity (gramOp G H A m s) s b :=
  D.gram_of_samples gs hs hp hb raw (D.compare_of_cost hs hp h)

theorem error_of_cost (D : ProjectionData n)
    (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (hs : Γ ⊢[PRAAx] symmetric H s) (hpiv : Γ ⊢[PRAAx] positivePivots H s)
    (hb : Γ ⊢[PRAAx] le two b)
    (c : Γ ⊢[PRAAx] D.coefficientTests (total q p d f) (args q p d f) b)
    (raw : Γ ⊢[PRAAx] D.sampleBudget H s b (total q p d f))
    (h : Γ ⊢[PRAAx] D.defectCost U G H A m s b (total q p d f) (args q p d f) x) :
    Γ ⊢[PRAAx] D.weightedError U G H A m s b (total q p d f) x :=
  D.error_of_samples hq hp hs hpiv hb c raw (D.compare_of_cost hs hpiv h)

#print axioms gram_of_cost
#print axioms error_of_cost

end LeanProofs.IPRA.Analysis.RationalProjectedEnergy.ProjectionData
