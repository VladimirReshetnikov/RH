import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalGramDiagonalCeiling
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryCeilings

/-! # The two ordinary height tests from the squared norms of basis columns

Use the same Gram determinant in the finite-place allowance and the
archimedean estimate. The replacement by the diagonal product applies
only on the archimedean side. -/

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open NearRowsCofinal (cutoffCoordinate)
open OrdinaryInvolutionQueryRule.Request (movingOrder)
open RHEndpointUnit (cutoff)
open TerminalContext (Uses close)
open TerminalModelGuard (theory maximal)
open TerminalModelNumerals (Generated)
open TerminalRateAccount (prepend item)
open LeanProofs.IPRA.Foundations.GapDecision (zabs)
open TerminalDeterminantProduct (clearing valuationClearing)
open TerminalJoinNearBound (rankFraction)
open RationalPrimeValuation (nonzero)
open RationalSupMetric (numeratorOf denominatorOf)
open TerminalRateCeiling (top bottom)
open TerminalRateClearing (denominator)
open RationalDeterminantGramMatrix (gramMatrix)
open RationalGramDiagonalCeiling (gram_diagonal_ceiling)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalSymmetricFactorization (symmetric positivePivots)
open RationalTriangularDeterminant (diagonalProduct)

/-- Test the exact diagonal product one numerator unit below the
maximum height available to the determinant. -/
def diagonalCeilings (y : PTm 1) : Prop :=
  let a := (ordinary y).actual cutoff y
  let t := a.tailOrder
  let s := a.movingInputs
  let T := movingOrder t
  ∀ (M : PRAModel) (x : M.V), Generated M x → dominates M x →
    M.tm.Holds (a.cofinalGuard t) ![x] →
    ∃ B H Y h r v : PTm 1,
      let m := h*v
      let W := gramMatrix H Y m
      let Q := determinant W m
      let U := diagonalProduct W m
      let z := principalData a t B
      let A := valuationClearing z h
      let Ω := theory M x
      let D := denominator s cutoffCoordinate T B
      let num := ZT.ofNat h*maximumHeight a t B Q h r v - ZT.ofNat one
      le one B ∈ Ω ∧ le one (clearing z A*h*r) ∈ Ω ∧
      rankFraction s cutoffCoordinate T r v ∈ Ω ∧
      symmetric H m ∈ Ω ∧ positivePivots H m ∈ Ω ∧ nonzero (determinant Y m) ∈ Ω ∧
      le (zabs (numeratorOf U)*bottom D num) (top D num*denominatorOf U) ∈ Ω

theorem reserved_of_diagonal (y : PTm 1) (bound : diagonalCeilings y) :
    ceilingNorms y true := by
  intro M x gen dom guard
  obtain ⟨B,H,Y,h,r,v,pos,rep,fit,sym,piv,basis,test⟩ := bound M x gen dom guard
  have ctx := prepend sym (prepend piv (prepend basis (prepend test
    (by simp [Uses] : Uses (theory M x) []))))
  have hq := gram_diagonal_ceiling H Y (h*v) _ _
    (item ctx 0) (item ctx 1) (item ctx 2) (item ctx 3)
  exact ⟨B,determinant (gramMatrix H Y (h*v)) (h*v),h,r,v,pos,rep,
    close (maximal M x) ctx hq.andE₁,fit,close (maximal M x) ctx hq.andE₂⟩

theorem rh_of_diagonal_ceilings_at_cutoff (h : diagonalCeilings cutoff) : RHDerivable :=
  rh_of_reserved_ceilings_at_cutoff (reserved_of_diagonal _ h)

theorem rh_of_diagonal_ceilings (first : diagonalCeilings cutoff)
    (_second : diagonalCeilings (two*cutoff)) :
    RHDerivable := rh_of_diagonal_ceilings_at_cutoff first

#print axioms reserved_of_diagonal
#print axioms rh_of_diagonal_ceilings_at_cutoff
#print axioms rh_of_diagonal_ceilings

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
