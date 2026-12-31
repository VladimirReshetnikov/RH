import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMatrixProducts
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalCentralProjection
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryMarkedCoefficients
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryWeightedProducts

/-! # Evaluation of the marked regular projector at the last lift

Read any table of rational class values through the lift with identity
second input. Multiplying by the marked kernel computes the sum over t
with the coefficient at t and the observation at the product ts. -/

set_option autoImplicit false
set_option maxHeartbeats 7100000
set_option maxRecDepth 88000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open GaussianPolynomialDeterminantTerms (cell)
open PrincipalSlots (first second width places groupRow groupSize unitRow liftBody
  markedKernel markedWeight markedParameter)
open RationalFiniteSum (sum)
open RationalMatrixAlgebra (matMul matEq matMul_replace_left)
open RationalPermutationSum (atIndex)
open RationalProjectedEnergy.Regular (central_projection_at labelTable kernelWeight)

def liftValues (W : PTm 3) (b x j B m a : PTm 1) :=
  labelTable (liftBody b x j B (unitRow x)) W (groupSize x) m (var 0) a

def projectedLift (W : PTm 3) (b x j B m a : PTm 1) :=
  matMul (markedKernel x) (liftValues W b x j B m a) (groupSize x) (groupSize x) m

def projectedSum (W : PTm 3) (b x j B s l a : PTm 1) :=
  let F := liftBody b x j B (groupRow x s)
  sum (atIndex (kernelWeight markedWeight W) F) (groupSize x)
    (pairT (var 0) (pairT (inst1 markedParameter x) (pairT l a)))

variable {M : PRAModel} {z : M.V} {b x j s l m : PTm 1}

theorem dominatesAt.projected_lift_at (hi : dominatesAt M z x)
    (hr : lt j (rowCount b x) ∈ theory M z)
    (hs : lt s (groupSize x) ∈ theory M z) (hl : lt l m ∈ theory M z)
    (W : PTm 3) (B a : PTm 1) :
    (cell (projectedLift W b x j B m a) s l ≐ projectedSum W b x j B s l a) ∈ theory M z := by
  ipra_derive [bd := hi.principal_parameters.1,proj := hi.marked_kernel,hs,hl,
    e := hi.reindex_lift hr hs B]
  exact central_projection_at W a (q := inst1 first x) (p := inst1 second x)
    (d := inst1 width x) (f := inst1 places x) bd.andE₁.andE₁ bd.andE₂.andE₁.andE₁
    proj.andE₁ hs hl e

theorem dominatesAt.projected_lift_fixed (hi : dominatesAt M z x) (W : PTm 3) (b j B m a : PTm 1) :
    let P := markedKernel x
    let N := groupSize x
    let V := projectedLift W b x j B m a
    matEq (matMul P V N N m) V N m ∈ theory M z := by
  intro P N V
  ipra_derive [h := hi.marked_kernel]
  exact matMul_replace_left (liftValues W b x j B m a) m h.andE₂

#print axioms dominatesAt.projected_lift_at
#print axioms dominatesAt.projected_lift_fixed

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
