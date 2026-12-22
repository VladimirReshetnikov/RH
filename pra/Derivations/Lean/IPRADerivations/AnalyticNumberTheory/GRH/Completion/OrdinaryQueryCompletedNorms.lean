import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalOrthogonalBasis
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryGramNorms
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryCeilings
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalDeterminantMenu

/-! # Ordinary queries with computed auxiliary columns and local shifts

Start from h·r independent columns in a positive definite metric.
Complete them once using coordinate vectors. Both the Hadamard bound
and every local fee use that same completion. Only the initial column
lengths and the diagonal of the metric need caps. The construction
of those columns, the rank and cap bounds, the local row systems
and the joint budget at both cutoffs remain open. -/

set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8500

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
open TerminalDeterminantProduct (clearing valuationClearing stackBudget menuFee local_stacks_of_menus)
open TerminalJoinNearBound (rankFraction)
open Primes (prime)
open GaussianPolynomialDeterminantTerms (cell)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalDeterminantGramMatrix (gramMatrix)
open RationalOrthogonalBasis (completeBasis completeBasisGain colVec completeBasis_rank_eq_m
  completeBasis_gram_log_under)
open RationalMatrixTraceAndProjectors (metricGram)
open RationalPositiveDefiniteInverse (quadForm)
open RationalGramBound (ratio)
open RationalArgmin (rationalLE)
open RationalSymmetricFactorization (symmetric positivePivots symmetric_positive_nonzero)
open RationalLocalLattice (hasFullColRank)
open RationalGramDefect (bestShift)
open RationalLogarithmRate (under)
open TerminalRateClearing (denominator)

def completionTest (y : PTm 1)
    (rows : PTm 1 → PTm 1 → PTm 1 → PTm 1 → PTm 1 → Set (Fm PTm 1) →
      TerminalOriginalPrimeExponent.SourceData → PTm 1 → ZB → Prop) : Prop :=
  let a := (ordinary y).actual cutoff y
  let t := a.tailOrder
  let s := a.movingInputs
  let T := movingOrder t
  ∀ (M : PRAModel) (x : M.V), Generated M x → dominates M x →
    M.tm.Holds (a.cofinalGuard t) ![x] →
    ∃ (B H V h r v a₁ d₁ a₂ d₂ : PTm 1) (α β arch : ZT 1),
      let m := h*v
      let u := h*r
      let Y := completeBasis H V m u
      let Q := determinant (gramMatrix H Y m) m
      let z := principalData a t B
      let A := valuationClearing z h
      let D := denominator s cutoffCoordinate T B
      let Ω := theory M x
      le one B ∈ Ω ∧ le one (clearing z A*h*r) ∈ Ω ∧
      rankFraction s cutoffCoordinate T r v ∈ Ω ∧
      symmetric H m ∈ Ω ∧ positivePivots H m ∈ Ω ∧ positivePivots (metricGram H V m u) u ∈ Ω ∧
      Fm.all (lt (var 0) (Syn.shift u) ⟶
        rationalLE (quadForm (Syn.shift H) (colVec (Syn.shift V) (Syn.shift m) (var 0)) (Syn.shift m))
          (Syn.shift (ratio a₁ d₁))) ∈ Ω ∧
      Fm.all (lt (var 0) (Syn.shift m) ⟶
        rationalLE (cell (Syn.shift H) (var 0) (var 0)) (Syn.shift (ratio a₂ d₂))) ∈ Ω ∧
      under a₁ d₁ D α ∈ Ω ∧ under a₂ d₂ D β ∈ Ω ∧
      zle (ZT.ofNat u*α + ZT.ofNat (PTm.monus m u)*β) (ZT.ofNat h*arch) ∈ Ω ∧
      stackBudget s T B (fieldDiscriminant s) Q h r v arch Ω (rows H V m h r Ω)

def completedNorms (y : PTm 1) : Prop :=
  completionTest y fun H V m h r Ω source N U =>
    let u := h*r
    let Y := completeBasis H V m u
    let c := completeBasisGain H V m u
    ∀ p : PTm 1, lt p N ∈ Ω → prime p ∈ Ω →
      ∃ R L : PTm 1, le (u+c) L ∈ Ω ∧ hasFullColRank p R L (u+c) ∈ Ω ∧
        zle (menuFee source p H Y R L h r c (bestShift p R Y L u c)) (U.val p (var 0)) ∈ Ω

theorem gram_of_completed_norms (y : PTm 1) (bound : completedNorms y) : gramNorms y := by
  intro M x gen dom guard
  obtain ⟨B,H,V,h,r,v,a₁,d₁,a₂,d₂,α,β,arch,pos,rep,fit,sym,piv,short,
    cap,diag,left,right,total,budget⟩ := bound M x gen dom guard
  let m := h*v
  let u := h*r
  let Y := completeBasis H V m u
  let c := completeBasisGain H V m u
  have nil : Uses (theory M x) [] := by simp [Uses]
  have ctx := prepend (ordinary_scale_pos y B dom pos) (prepend sym (prepend piv (prepend short
    (prepend cap (prepend diag (prepend left (prepend right (prepend total nil))))))))
  have metric := close (maximal M x) ctx (symmetric_positive_nonzero H m (item ctx 1) (item ctx 2))
  have dim := close (maximal M x) ctx (completeBasis_rank_eq_m H V m u
    (item ctx 1) (item ctx 2) (item ctx 3)).andE₂.andE₁
  have size := completeBasis_gram_log_under H V m u a₁ d₁ a₂ d₂ _ α β (ZT.ofNat h*arch)
    (item ctx 0) (item ctx 1) (item ctx 2) (item ctx 3) (item ctx 4)
    (item ctx 5) (item ctx 6) (item ctx 7) (item ctx 8)
  have basis := close (maximal M x) ctx size.andE₁
  refine ⟨B,H,Y,h,r,v,arch,pos,rep,metric,basis,fit,close (maximal M x) ctx size.andE₂.andE₂,?_⟩
  obtain ⟨U,a,b,g,rows,rest⟩ := budget
  exact ⟨U,a,b,g,local_stacks_of_menus _ H Y m h r c _ U dim metric basis rows,rest⟩

theorem rh_of_completed_norms_at_cutoff (h : completedNorms cutoff) : RHDerivable :=
  rh_of_gram_norms_at_cutoff (gram_of_completed_norms _ h)

theorem rh_of_completed_norms (first : completedNorms cutoff) (_second : completedNorms (two*cutoff)) :
    RHDerivable := rh_of_completed_norms_at_cutoff first

#print axioms gram_of_completed_norms
#print axioms rh_of_completed_norms_at_cutoff
#print axioms rh_of_completed_norms

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
