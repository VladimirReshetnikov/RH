import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalRotationSamples
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalRotationRows

/-! # Comparing the Gram and projected defects one sampled row at a time

The two comparisons use the same near-isometry test for the sampled
matrices. This test involves no target energy. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 24000

namespace LeanProofs.IPRA.Analysis.RationalProjectedEnergy.ProjectionData

open_ipra
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded.Simultaneous (total args)
open RationalMatrixAlgebra (identityMat matEq matMul matMul_id_left)
open RationalMatrixAverages (weightedDefect)
open RationalMatrixFamilies (uniformDefects rowDiscrepancies discrepancyMass_of_rows rotationCost_bound)
open RationalMatrixTraceAndProjectors (matSub)
open RationalMetricTraceInequalities (rectMetricAdjoint)
open RationalSymmetricFactorization (symmetric positivePivots)
open Regular (centralKernel)

variable {n : ℕ} {Γ : List (Fm PTm n)} {U : PTm 2}
  {G H M A Y m s b N x q p d f : PTm n}

def nearlyUnitary (D : ProjectionData n) (H s : PTm n) :=
  uniformDefects D.unitary H (num 8) s D.subgroupSize D.unitaryArg

def rowTests (D : ProjectionData n) (H M Y s b N : PTm n) :=
  rowDiscrepancies D.error D.locate D.unitary H H M Y s N D.subgroupSize
    D.errorArg D.indexArg D.unitaryArg (pw b (num 31)) s

def gramRows (D : ProjectionData n) (G H A m s b N : PTm n) :=
  D.rowTests H (identityMat N) (matSub (gramOp G H A m s) (identityMat s) s s) s b N

def defectRows (D : ProjectionData n) (U : PTm 2) (G H A m s b N u x : PTm n) :=
  let M := centralKernel D.coeff N u D.coeffArg
  let Y := weightedDefect D.coeff U D.model (rectMetricAdjoint G H A m s) A s m N D.coeffArg x D.modelArg
  D.rowTests H M Y s b N

theorem cost_of_rows (D : ProjectionData n)
    (hs : Γ ⊢[PRAAx] symmetric H s) (hp : Γ ⊢[PRAAx] positivePivots H s)
    (sym : Γ ⊢[PRAAx] symmetric M N) (idem : Γ ⊢[PRAAx] matEq (matMul M M N N N) M N N)
    (hb : Γ ⊢[PRAAx] le two b) (raw : Γ ⊢[PRAAx] D.sampleBudget H s b N)
    (uniform : Γ ⊢[PRAAx] D.nearlyUnitary H s) (h : Γ ⊢[PRAAx] D.rowTests H M Y s b N) :
    Γ ⊢[PRAAx] D.costBound H M Y s b N :=
  rotationCost_bound hs hp hs hp sym idem raw.andE₁ raw.andE₂.andE₁ hb raw.andE₂.andE₂
    (discrepancyMass_of_rows h) uniform

theorem gramCost_of_rows (D : ProjectionData n)
    (hs : Γ ⊢[PRAAx] symmetric H s) (hp : Γ ⊢[PRAAx] positivePivots H s)
    (hb : Γ ⊢[PRAAx] le two b) (raw : Γ ⊢[PRAAx] D.sampleBudget H s b N)
    (uniform : Γ ⊢[PRAAx] D.nearlyUnitary H s) (h : Γ ⊢[PRAAx] D.gramRows G H A m s b N) :
    Γ ⊢[PRAAx] D.gramCost G H A m s b N :=
  D.cost_of_rows hs hp (RationalIdentityMetric.sym N) (matMul_id_left _ _ _) hb raw uniform h

theorem defectCost_of_rows (D : ProjectionData n)
    (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (hs : Γ ⊢[PRAAx] symmetric H s) (hpiv : Γ ⊢[PRAAx] positivePivots H s)
    (hb : Γ ⊢[PRAAx] le two b)
    (c : Γ ⊢[PRAAx] D.coefficientTests (total q p d f) (args q p d f) b)
    (raw : Γ ⊢[PRAAx] D.sampleBudget H s b (total q p d f))
    (uniform : Γ ⊢[PRAAx] D.nearlyUnitary H s)
    (h : Γ ⊢[PRAAx] D.defectRows U G H A m s b (total q p d f) (args q p d f) x) :
    Γ ⊢[PRAAx] D.defectCost U G H A m s b (total q p d f) (args q p d f) x := by
  have reg := D.withKernel_tests hq hp c.andE₁ c.andE₂.andE₁
  exact D.cost_of_rows hs hpiv reg.andE₂.andE₁ reg.andE₂.andE₂.andE₁ hb raw uniform h

#print axioms cost_of_rows
#print axioms gramCost_of_rows
#print axioms defectCost_of_rows

end LeanProofs.IPRA.Analysis.RationalProjectedEnergy.ProjectionData
