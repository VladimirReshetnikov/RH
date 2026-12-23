import IPRADerivations.Analysis.RationalArithmetic.FiniteProducts.FactorOperations.RationalRepeatedProduct
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryNormFactors
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalDyadicConstantBudget

/-! # One Gram factor and one product of all lift factors

Let m be the number of lifts. At common degree em take the m-th
power of the Gram factor and use the same rational product of all
lifts at each index. The original rational code is the m-th power
of their product. The price test is a single scalar inequality.

This is a sufficient criterion. The bounds must be proved at the
mesh computed from these factors. -/

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 35000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GeneratedModels (Generated theory)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open NearRowsCofinal (cutoffCoordinate)
open OrdinaryInvolutionQueryRule (Request)
open OrdinaryInvolutionQueryRule.Request (movingOrder)
open PrimeRemainderAdmissibleRanks (nearRank)
open RationalAlgebra (multiply_congr)
open RationalArithmetic (multiply)
open RationalDividedPowers (distributed)
open RationalFiniteProduct (repeated_product)
open RationalPrimeValuation (nonzero nonzero_congr nonzero_multiply nonzero_power)
open RationalScalarPowerGaussianEmbedding renaming power → scalarPower
open RHEndpointUnit (cutoff)
open TerminalDeterminantProduct.DyadicLift (absolute_of_constant constantTest)
open TerminalJoinNearBound (rankFraction)

structure NormPair where
  rank : PTm 1
  dimension : PTm 1
  degree : PTm 1
  powerIndex : PTm 1
  gram : PTm 1
  lifts : PTm 1

namespace NormPair

variable {Γ : List (Fm PTm 1)} (w : NormPair) (q : Request)

def factors : NormFactors :=
  let m := nearRank cutoffCoordinate
  ⟨w.rank,w.dimension,w.degree*m,w.powerIndex,scalarPower w.gram m,Syn.shift w.lifts⟩

theorem original_eq :
    Γ ⊢[PRAAx] w.factors.original ≐
      scalarPower (multiply w.gram w.lifts) (nearRank cutoffCoordinate) := by
  let m := nearRank cutoffCoordinate
  exact (multiply_congr (.eqRefl _) (repeated_product w.lifts m)).eqTrans
    (distributed w.gram w.lifts m).eqSymm

def liftBound :=
  let F := w.factors
  let z := principalData q q.tailOrder (F.precision q)
  constantTest z (F.scale q) F.power (F.beta q) (F.jet q) (F.units q) w.dimension w.lifts (F.fees q)

theorem lift_bound (h : Γ ⊢[PRAAx] w.liftBound q) :
    Γ ⊢[PRAAx] w.factors.liftBound q := by
  let F := w.factors
  let z := principalData q q.tailOrder (F.precision q)
  exact absolute_of_constant z (F.scale q) F.power (F.beta q) (F.jet q) (F.units q)
    w.dimension w.lifts (F.fees q) h

def tests :=
  le one w.rank ⋏ le w.rank w.dimension ⋏
    rankFraction q.movingInputs cutoffCoordinate (movingOrder q.tailOrder) w.rank w.dimension ⋏
    le one w.degree ⋏ nonzero w.gram ⋏ nonzero w.lifts ⋏ w.factors.gramBound q ⋏ w.liftBound q

theorem factors_of_tests (ok : Γ ⊢[PRAAx] w.tests q) :
    Γ ⊢[PRAAx] w.factors.tests q := by
  unfold tests at ok
  ipra_rcases ok as ⟨hr,rv,fit,he,gram,lifts,cap,pay⟩
  have live := nonzero_power (nearRank cutoffCoordinate) (nonzero_multiply gram lifts)
  refine .andI hr (.andI rv (.andI fit (.andI (Common.one_le_mul _ _ he
    (pw_one_le Common.one_le_two _)) (.andI ?_ (.andI cap (w.lift_bound q pay))))))
  exact nonzero_congr w.original_eq.eqSymm live

end NormPair

def pairNorms (y : PTm 1) :=
  let q := (ordinary y).actual cutoff y
  ∀ (M : PRAModel) (x : M.V), Generated M x → dominates M x →
    ∃ w : NormPair, w.tests q ∈ theory M x

theorem factors_of_pairs (y : PTm 1) (tests : pairNorms y) : factorNorms y := by
  intro M x gen dom
  obtain ⟨w,ok⟩ := tests M x gen dom
  refine ⟨w.factors,?_⟩
  ipra_derive [ok]
  exact w.factors_of_tests _ ok

theorem rh_of_pairs_at_cutoff (tests : pairNorms cutoff) : RHDerivable :=
  rh_of_factors_at_cutoff (factors_of_pairs cutoff tests)

#print axioms NormPair.original_eq
#print axioms NormPair.lift_bound
#print axioms NormPair.factors_of_tests
#print axioms factors_of_pairs
#print axioms rh_of_pairs_at_cutoff

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
