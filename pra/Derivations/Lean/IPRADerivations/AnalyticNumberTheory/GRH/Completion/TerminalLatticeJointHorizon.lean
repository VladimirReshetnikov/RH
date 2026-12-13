import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeJointRectangle

/-! Use the original Hankel determinant itself for the pivot clock.
The mixed trace test only reaches one more than the numerator
valuation of this determinant. -/

set_option autoImplicit false
set_option maxHeartbeats 410000
set_option maxRecDepth 7100

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeJoint

open_ipra exports
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalFiberVandermonde (table table_lookup)
open GaussianRationalRightMapRank (rightMap right_map_cell subst_rightMap)
open Primes (prime)
open SpreadCodedPAdicIntegrality (matIntegral matDivisible matDivisibleRow matDivisible_at
  matIntegral_rightMap subst_matIntegral subst_matDivisible qDivisible qDivisible_congr)
open SpreadMatrixTrace (same row read chain flip pre post assoc subst_same)
open TerminalLatticePolynomial (power subst_power power_zero power_succ power_canonical mapped)
open SpreadCodedMatrixAlgebra (rightMap_canonical rightMap_id_left)
open SpreadMatrixTrace (tr cyclic trace_eq)
open TerminalLatticeKrylov (sample col col_at col_orbit col_product)
open TerminalLatticeBlocks (vector seed repeatMatrix repeat_power vector_product full_orbit slice_same
  diagonalRow trace_vector)
open TerminalIndexedMatrix (lift)
open TerminalLatticePolynomial (exactTraces subst_exactTraces subst_mapped)
open TerminalLatticeBlocks (subst_repeatMatrix)
open TerminalLatticeKrylov (subst_col)
open TerminalIndexedMatrix (subst_lift)
open TerminalTraceRecovery (hankel subst_hankel nonsingular subst_nonsingular)
open TerminalLatticeDescent (limit subst_limit horizon subst_guard subst_run hankel_rank)
open TerminalLatticeMixed (orbit subst_orbit)
open SpreadCodedPAdicIntegrality (qIntegral subst_qIntegral)
open TerminalLatticePolynomial (annihilator adjusted)
open TerminalCorrectedElement (element)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianPolynomialMonicCompanion (rowShape)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def rectangle (p T A W s m : PTm n) :=
  localTrace p A W s (width m) (succ (limit p (hankel T m) m))

ipra_subst rectangle

theorem moments (p T A W X s m : PTm n)
    (hs : Γ ⊢[PRAAx] le one s) (hn : Γ ⊢[PRAAx] nonsingular T m)
    (t : Γ ⊢[PRAAx] exactTraces A s T m)
    (h : Γ ⊢[PRAAx] mapped (inputs A s m) (lift X m) (repeatMatrix W s) (s*s) m)
    (b : Γ ⊢[PRAAx] rectangle p T A W s m) :
    Γ ⊢[PRAAx] TerminalIndexSplit.moments p (hankel T m) X m := by
  have a := hankel_rank _ _ hn
  ipra_rw [TerminalLatticeChart.cost_eq] at a using [RationalPrimeValuation.subst_nonzero]
  refine .andI a ?_
  unfold horizon
  ipra_enter [hj,_fit] with [hs,t,h,b] using [subst_run,subst_guard,subst_limit,subst_hankel,
    subst_exactTraces,subst_mapped,subst_inputs,subst_lift,subst_repeatMatrix,subst_rectangle]
  ipra_rw [TerminalLatticeDescent.start] using [subst_guard]
  ipra_scope j sh Δ shifting [p,T,X,m]
  ipra_specialize b at j as r with [hj] using [rectangle,localTrace,subst_localLine,subst_limit,
    subst_hankel,subst_width]
  have g := full_observation _ _ _ _ _ _ _ _ hs t h r
  have e : Δ ⊢[PRAAx] same (lift (RationalMatrixProductDeterminant.product (hankel T' m') (orbit X' m' j) m') m')
      (rightMap (lift (hankel T' m') m') (lift (orbit X' m' j) m') m' m' m') m' m' :=
    TerminalIndexedMatrix.lift_product _ _ _
  exact TerminalLatticeApprox.product_int _ _ _ _ (SpreadCodedPAdicIntegrality.matDivisible_of_same e g)

theorem charged_moments (p T c A F D G V s m u : PTm n)
    (hs : Γ ⊢[PRAAx] le one s) (hm : Γ ⊢[PRAAx] le one m)
    (len : Γ ⊢[PRAAx] length F ≐ m) (hf : Γ ⊢[PRAAx] rowShape F m zero)
    (hn : Γ ⊢[PRAAx] nonsingular T m)
    (t : Γ ⊢[PRAAx] exactTraces A s T m)
    (f : Γ ⊢[PRAAx] annihilator F A s m)
    (b : Γ ⊢[PRAAx] rectangle p T A (adjusted c A D G V s m u) s m) :
    Γ ⊢[PRAAx] TerminalIndexSplit.moments p (hankel T m)
      (TerminalLatticeMixed.action c F (element F D G V m u) m) m :=
  moments _ _ _ _ _ _ _ hs hn t (intrinsic_map _ _ _ _ _ _ _ _ _ hs hm len hf f) b

#print axioms moments
#print axioms charged_moments

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeJoint
