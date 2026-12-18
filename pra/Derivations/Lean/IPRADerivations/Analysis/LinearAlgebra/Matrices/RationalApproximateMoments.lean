import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalApproximateConvolution
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalIdentityMetric
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalKernelMoments

/-! # One approximate averaging argument for the Gram and weighted errors

Use the identity on the group ranks to bound the Gram error.
Use the central projector for the weighted error. In both cases
the error allowance and the original mass use the same scale. -/

set_option autoImplicit false
set_option maxHeartbeats 1150000
set_option maxRecDepth 21000

namespace LeanProofs.IPRA.Analysis.RationalProjectedEnergy.ProjectionData

open_ipra
open LeanProofs.IPRA.Combinatorics.FiniteRetraction (embeds)
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded.Simultaneous (total args)
open GaussianRationalSyntheticBounds (natCode)
open RationalAlgebra (multiply_congr)
open RationalArgmin (rationalLE rationalLE_congr)
open RationalArithmetic (multiply)
open RationalMatrixAlgebra (matEq matMul identityMat matMul_id_left)
open RationalMatrixAverages (weightedDefect)
open RationalMatrixFamilies (averageLower approximate_weighted_bound convolution_room mass)
open RationalMatrixTraceAndProjectors (matSub)
open RationalMetricTraceInequalities (rectMetricAdjoint matTrace_selfAdjoint_sq_eq_hsNormSq
  selfAdjoint_mul_adjoint_left selfAdjoint_id selfAdjoint_sub)
open RationalSymmetricFactorization (symmetric positivePivots symmetric_positive_nonzero)
open Regular (centralKernel)

variable {n : ℕ} {Γ : List (Fm PTm n)} {U : PTm 2}
  {G H M A Y m s b N x ε q p d f : PTm n}

def sampleBudget (D : ProjectionData n) (H s b N : PTm n) :=
  let J := D.subgroupSize
  le one J ⋏ embeds D.locate D.decode J N D.indexArg ⋏
    rationalLE (multiply (natCode (pw b (num 30))) (mass D.error H H s N D.errorArg)) (natCode (J*s))

def comparison (D : ProjectionData n) (H M Y s b N ε : PTm n) :=
  let J := D.subgroupSize
  averageLower D.error D.locate H H M Y s N J D.errorArg D.indexArg two ε ⋏
    rationalLE (multiply (natCode (pw b (num 30))) ε) (natCode (J*s))

theorem small_of_samples (D : ProjectionData n)
    (hs : Γ ⊢[PRAAx] symmetric H s) (hp : Γ ⊢[PRAAx] positivePivots H s)
    (hb : Γ ⊢[PRAAx] le two b)
    (sym : Γ ⊢[PRAAx] symmetric M N) (idem : Γ ⊢[PRAAx] matEq (matMul M M N N N) M N N)
    (raw : Γ ⊢[PRAAx] D.sampleBudget H s b N) (h : Γ ⊢[PRAAx] D.comparison H M Y s b N ε) :
    Γ ⊢[PRAAx] smallError H Y s b :=
  approximate_weighted_bound hs hp hs hp sym idem raw.andE₁ raw.andE₂.andE₁
    (pw_one_le (le_trans Common.one_le_two hb) _) (convolution_room hb)
    h.andE₁ raw.andE₂.andE₂ h.andE₂

def gramComparison (D : ProjectionData n) (G H A m s b N ε : PTm n) :=
  D.comparison H (identityMat N) (matSub (gramOp G H A m s) (identityMat s) s s) s b N ε

theorem gram_of_samples (D : ProjectionData n)
    (gs : Γ ⊢[PRAAx] symmetric G m) (hs : Γ ⊢[PRAAx] symmetric H s)
    (hp : Γ ⊢[PRAAx] positivePivots H s) (hb : Γ ⊢[PRAAx] le two b)
    (raw : Γ ⊢[PRAAx] D.sampleBudget H s b N)
    (h : Γ ⊢[PRAAx] D.gramComparison G H A m s b N ε) :
    Γ ⊢[PRAAx] nearIdentity (gramOp G H A m s) s b := by
  have nz := symmetric_positive_nonzero H s hs hp
  have sym := selfAdjoint_sub (selfAdjoint_mul_adjoint_left G H A m s gs hs nz) (selfAdjoint_id H s)
  have e := matTrace_selfAdjoint_sq_eq_hsNormSq H _ s nz sym
  exact rationalLE_congr (multiply_congr (.eqRefl _) e.eqSymm) (.eqRefl _)
    (D.small_of_samples hs hp hb (RationalIdentityMetric.sym N) (matMul_id_left _ _ _) raw h)

def defectComparison (D : ProjectionData n) (U : PTm 2) (G H A m s b N u x ε : PTm n) :=
  let M := centralKernel D.coeff N u D.coeffArg
  let Y := weightedDefect D.coeff U D.model (rectMetricAdjoint G H A m s) A s m N D.coeffArg x D.modelArg
  D.comparison H M Y s b N ε

theorem error_of_samples (D : ProjectionData n)
    (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (hs : Γ ⊢[PRAAx] symmetric H s) (hpiv : Γ ⊢[PRAAx] positivePivots H s)
    (hb : Γ ⊢[PRAAx] le two b)
    (c : Γ ⊢[PRAAx] D.coefficientTests (total q p d f) (args q p d f) b)
    (raw : Γ ⊢[PRAAx] D.sampleBudget H s b (total q p d f))
    (h : Γ ⊢[PRAAx] D.defectComparison U G H A m s b (total q p d f) (args q p d f) x ε) :
    Γ ⊢[PRAAx] D.weightedError U G H A m s b (total q p d f) x := by
  have reg := D.withKernel_tests hq hp c.andE₁ c.andE₂.andE₁
  exact D.small_of_samples hs hpiv hb reg.andE₂.andE₁ reg.andE₂.andE₂.andE₁ raw h

#print axioms gram_of_samples
#print axioms error_of_samples

end LeanProofs.IPRA.Analysis.RationalProjectedEnergy.ProjectionData
