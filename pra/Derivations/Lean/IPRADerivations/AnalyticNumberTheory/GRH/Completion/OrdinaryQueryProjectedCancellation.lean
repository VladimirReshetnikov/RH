import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryClassProjection
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnPrimaryAnnihilation

/-! # Both radical sums vanish on the projected lift

The auxiliary rank is prime. Each proper width therefore gives a pair
of cancellation identities, uniformly in the class lookup cutoff and
the input table. -/

set_option autoImplicit false
set_option maxHeartbeats 5600000
set_option maxRecDepth 82000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open ModularArithmetic.ColumnFrames.PrimaryFamily (primary_kernel_tests primary_projection_tests
  primaryTest)
open PrimeRemainderAdmissibleRanks (auxiliary_rank_prime)
open PrincipalSlots (first second width places markedKernel marked_parameter_at groupSize)
open RationalProjectedEnergy.Regular (liftLeftTest liftRightTest)
open RationalBlockTriangular (zeroMat)
open RationalMatrixAlgebra (matMul matEq)

variable {M : PRAModel} {z : M.V} {x r : PTm 1}

theorem dominatesAt.width_prime (hi : dominatesAt M z x) :
    Primes.prime (inst1 width x) ∈ theory M z := by
  ipra_derive [dim := hi.principal_parameters.2.2,h := hi.cutoff_40]
  exact Valuation.prime_congr dim.eqSymm
    (auxiliary_rank_prime _ (le_trans (by ipra_le!) h))

def radicalPair (x r V m : PTm 1) :=
  let q := inst1 first x
  let p := inst1 second x
  let d := inst1 width x
  let f := inst1 places x
  let N := groupSize x
  let S := liftLeftTest q p d f (primaryTest q d f r)
  let T := liftRightTest q p d f (primaryTest p d f r)
  matEq (matMul S V N N m) (zeroMat N m) N m ⋏ matEq (matMul T V N N m) (zeroMat N m) N m

theorem dominatesAt.marked_kernel_tests (hi : dominatesAt M z x)
    (hl : le one r ∈ theory M z) (hr : lt r (inst1 width x) ∈ theory M z) :
    radicalPair x r (markedKernel x) (groupSize x) ∈ theory M z := by
  rw [markedKernel,marked_parameter_at]
  ipra_derive [bd := hi.principal_parameters.1,d := hi.width_prime,hl,hr]
  exact primary_kernel_tests (inst1 places x) bd.andE₁ bd.andE₂.andE₁ d hl hr

theorem dominatesAt.projected_lift_tests (hi : dominatesAt M z x)
    (hl : le one r ∈ theory M z) (hr : lt r (inst1 width x) ∈ theory M z)
    (W : PTm 3) (b j B m a : PTm 1) :
    radicalPair x r (projectedLift W b x j B m a) m ∈ theory M z := by
  rw [projectedLift,markedKernel,marked_parameter_at]
  ipra_derive [bd := hi.principal_parameters.1,d := hi.width_prime,hl,hr]
  exact primary_projection_tests (inst1 places x) (liftValues W b x j B m a) m
    bd.andE₁ bd.andE₂.andE₁ d hl hr

#print axioms dominatesAt.width_prime
#print axioms dominatesAt.marked_kernel_tests
#print axioms dominatesAt.projected_lift_tests

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
