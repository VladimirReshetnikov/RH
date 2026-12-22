import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryGramNorms
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryCeilings
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalDeterminantGramCap
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalPositiveDefiniteHadamard

/-! # The two queries from a positive definite metric and its column lengths

The earlier reductions present the metric as `Lᵀ D L` and cap the
columns of `L Y` read in the frame. The Schur-complement factorization
removes the frame: a symmetric metric whose pivots are positive is
nonsingular and has Hadamard's bound by itself, and the caps can be
placed on the diagonal cells of `Yᵀ H Y`, which are the squared lengths
of the columns of `Y` in the metric.

So each query asks here for a symmetric rational metric `H` with
positive pivots, a basis `Y` with nonzero determinant, and for each
`i < m` a cap `a(i,q)/g(i,q)` on the `i`-th diagonal cell of `Yᵀ H Y`.
The determinant `Q` of `Yᵀ H Y` is then bounded by the product of the
caps, and `Q ≠ 0`. `definiteNorms` asks for the logarithmic price of
that product and gives `gramNorms`; `definiteCeilings` asks for one
comparison of natural numbers and gives `ceilingNorms y true`.

Nothing is discharged. The metric, the basis and the caps are inputs,
and so are the stack estimates. What a query asks for is now the
metric, the basis and the lengths alone: no frame, no weights, and no
reading of the columns in a frame. -/

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 7600

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GapDecision (zabs)
open NearRowsCofinal (cutoffCoordinate)
open OrdinaryInvolutionQueryRule.Request (movingOrder)
open RHEndpointUnit (cutoff)
open TerminalContext (Uses close)
open TerminalModelGuard (theory maximal)
open TerminalModelNumerals (Generated)
open TerminalRateAccount (prepend item)
open TerminalDeterminantProduct (clearing valuationClearing stackEstimates)
open TerminalJoinNearBound (rankFraction)
open RationalPrimeValuation (nonzero)
open RationalSupMetric (numeratorOf denominatorOf)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalDeterminantGramMatrix (gramMatrix gram_matrix_value)
open RationalGramColumnBound (ratioBody positiveDens natProd)
open RationalPositiveDefiniteHadamard (gramDiagonalCaps symmetric_positive_gram_bounded
  symmetric_positive_gram_ceiling)
open RationalSymmetricFactorization (symmetric positivePivots symmetric_positive_nonzero)
open TerminalRateCeiling (under top bottom)
open TerminalRateClearing (denominator)
open TerminalDeterminantGramCap (rational_under under_weaken)

/-- The Gram query with the metric given as a symmetric table with
positive pivots and the caps placed on the squared column lengths. -/
def definiteNorms (y : PTm 1) : Prop :=
  let a := (ordinary y).actual cutoff y
  let t := a.tailOrder
  let s := a.movingInputs
  let T := movingOrder t
  ∀ (M : PRAModel) (x : M.V), Generated M x → dominates M x →
    M.tm.Holds (a.cofinalGuard t) ![x] →
    ∃ (c g : PTm 2) (B H Y h r v q : PTm 1) (α arch : ZT 1),
      let m := h*v
      let Q := determinant (gramMatrix H Y m) m
      let D := denominator s cutoffCoordinate T B
      let z := principalData a t B
      let A := valuationClearing z h
      let Ω := theory M x
      le one B ∈ Ω ∧ le one (clearing z A*h*r) ∈ Ω ∧
      rankFraction s cutoffCoordinate T r v ∈ Ω ∧
      le one D ∈ Ω ∧
      symmetric H m ∈ Ω ∧ positivePivots H m ∈ Ω ∧
      nonzero (determinant Y m) ∈ Ω ∧ positiveDens g m q ∈ Ω ∧
      gramDiagonalCaps (ratioBody c g) (gramMatrix H Y m) m q ∈ Ω ∧
      under (natProd c m q) (natProd g m q) D α ∈ Ω ∧
      zle α (ZT.ofNat h*arch) ∈ Ω ∧
      stackEstimates s T B (fieldDiscriminant s) Q h r v arch Ω

theorem gram_of_definite_norms (y : PTm 1) (bound : definiteNorms y) : gramNorms y := by
  intro M x gen dom guard
  obtain ⟨c,g,B,H,Y,h,r,v,q,α,arch,pos,rep,fit,hD,hSym,hPiv,hY,hg,caps,rate,hα,prices⟩ :=
    bound M x gen dom guard
  have ctx := prepend hD (prepend hSym (prepend hPiv (prepend hY (prepend hg (prepend caps
    (prepend rate (prepend hα (by simp [Uses] : Uses (theory M x) []))))))))
  have hH := symmetric_positive_nonzero H (h*v) (item ctx 1) (item ctx 2)
  have hQ := (gram_matrix_value two H Y (h*v) PhiLower.prime_two hH (item ctx 3)).andE₁
  have nzH := close (maximal M x) ctx hH
  have size := close (maximal M x) ctx
    (under_weaken (item ctx 0)
      (rational_under (determinant (gramMatrix H Y (h*v)) (h*v))
        (natProd c (h*v) q) (natProd g (h*v) q) _ α hQ
        (symmetric_positive_gram_bounded c g H Y (h*v) q (item ctx 1) (item ctx 2) (item ctx 4)
          (item ctx 5))
        (item ctx 6))
      (item ctx 7))
  exact ⟨B,H,Y,h,r,v,arch,pos,rep,nzH,hY,fit,size,prices⟩

theorem rh_of_definite_norms_at_cutoff (h : definiteNorms cutoff) : RHDerivable :=
  rh_of_gram_norms_at_cutoff (gram_of_definite_norms _ h)

theorem rh_of_definite_norms (first : definiteNorms cutoff) (_second : definiteNorms (two*cutoff)) :
    RHDerivable := rh_of_definite_norms_at_cutoff first

/-- The reserved ceiling query with the same metric and caps, and one
comparison of natural numbers in place of the price. -/
def definiteCeilings (y : PTm 1) : Prop :=
  let a := (ordinary y).actual cutoff y
  let t := a.tailOrder
  let s := a.movingInputs
  let T := movingOrder t
  ∀ (M : PRAModel) (x : M.V), Generated M x → dominates M x →
    M.tm.Holds (a.cofinalGuard t) ![x] →
    ∃ (c g : PTm 2) (B H Y h r v q : PTm 1),
      let m := h*v
      let Q := determinant (gramMatrix H Y m) m
      let D := denominator s cutoffCoordinate T B
      let num := ZT.ofNat h*maximumHeight a t B Q h r v-ZT.ofNat one
      let z := principalData a t B
      let A := valuationClearing z h
      let Ω := theory M x
      le one B ∈ Ω ∧ le one (clearing z A*h*r) ∈ Ω ∧
      rankFraction s cutoffCoordinate T r v ∈ Ω ∧
      symmetric H m ∈ Ω ∧ positivePivots H m ∈ Ω ∧
      nonzero (determinant Y m) ∈ Ω ∧ positiveDens g m q ∈ Ω ∧
      gramDiagonalCaps (ratioBody c g) (gramMatrix H Y m) m q ∈ Ω ∧
      le (natProd c m q*bottom D num) (top D num*natProd g m q) ∈ Ω

theorem ceiling_of_definite_ceilings (y : PTm 1) (bound : definiteCeilings y) :
    ceilingNorms y true := by
  intro M x gen dom guard
  obtain ⟨c,g,B,H,Y,h,r,v,q,pos,rep,fit,hSym,hPiv,hY,hg,caps,cross⟩ := bound M x gen dom guard
  have ctx := prepend hSym (prepend hPiv (prepend hY (prepend hg (prepend caps (prepend cross
    (by simp [Uses] : Uses (theory M x) []))))))
  have both := symmetric_positive_gram_ceiling c g H Y (h*v) q _ _
    (item ctx 0) (item ctx 1) (item ctx 2) (item ctx 3) (item ctx 4) (item ctx 5)
  exact ⟨B,determinant (gramMatrix H Y (h*v)) (h*v),h,r,v,pos,rep,
    close (maximal M x) ctx both.andE₁,fit,close (maximal M x) ctx both.andE₂⟩

theorem rh_of_definite_ceilings_at_cutoff (h : definiteCeilings cutoff) : RHDerivable :=
  rh_of_reserved_ceilings_at_cutoff (ceiling_of_definite_ceilings _ h)

theorem rh_of_definite_ceilings (first : definiteCeilings cutoff)
    (_second : definiteCeilings (two*cutoff)) :
    RHDerivable := rh_of_definite_ceilings_at_cutoff first

#print axioms gram_of_definite_norms
#print axioms rh_of_definite_norms_at_cutoff
#print axioms rh_of_definite_norms
#print axioms ceiling_of_definite_ceilings
#print axioms rh_of_definite_ceilings_at_cutoff
#print axioms rh_of_definite_ceilings

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
