import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalIndependentColumns
import IPRADerivations.Analysis.Polynomials.RootFinding.Descent.GaussianDescentClockArithmetic
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryCoordinateNorms

/-! # The ordinary queries from a list of short columns

The requested rank is the least integer satisfying the rank fraction.
Select the first h·r accepted columns for this rank r, preserving
the cap on squared length. The list may be redundant. A lower bound
on the number accepted, short input columns and the joint estimates
for the resulting basis are still needed. -/

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8200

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
open TerminalDeterminantProduct (clearing valuationClearing stackBudget coordinateRow)
open TerminalJoinNearBound (rankFraction farCutoff base)
open TerminalLongFormBudget (rankFactor)
open GaussianDescentClockArithmetic (ceiling ceiling_lower ceiling_least)
open GaussianPolynomialDeterminantTerms (cell)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalDeterminantGramMatrix (gramMatrix)
open RationalOrthogonalBasis (completeBasis)
open RationalIndependentColumns (selectedRank selectedBlock columnCap independent_short_columns)
open RationalGramBound (ratio)
open RationalArgmin (rationalLE)
open RationalSymmetricFactorization (symmetric positivePivots)
open RationalLogarithmRate (under)
open TerminalRateClearing (denominator)

variable {Γ : List (Fm PTm 1)}

def requiredRank (s : PrimeRemainderPairedSourceConfiguration.Inputs) (t v : PTm 1) :=
  let K := rankFactor (farCutoff s cutoffCoordinate t) (base s cutoffCoordinate t)
  ceiling (K*v) (K+one)

theorem required_rank_fits (s : PrimeRemainderPairedSourceConfiguration.Inputs) (t v : PTm 1) :
    Γ ⊢[PRAAx] rankFraction s cutoffCoordinate t (requiredRank s t v) v :=
  ceiling_lower _ _ (le_add_left one _)

theorem required_rank_least (s : PrimeRemainderPairedSourceConfiguration.Inputs) (t v r : PTm 1)
    (fit : Γ ⊢[PRAAx] rankFraction s cutoffCoordinate t r v) :
    Γ ⊢[PRAAx] le (requiredRank s t v) r :=
  ceiling_least _ _ _ (le_add_left one _) fit

def poolNorms (y : PTm 1)
    (test : Set (Fm PTm 1) → PTm 1 → PTm 1 → PTm 1 → PTm 1 → PTm 1 → Prop) : Prop :=
  let a := (ordinary y).actual cutoff y
  let t := a.tailOrder
  let s := a.movingInputs
  let T := movingOrder t
  ∀ (M : PRAModel) (x : M.V), Generated M x → dominates M x →
    M.tm.Holds (a.cofinalGuard t) ![x] →
    ∃ (B H W k h v a₁ d₁ a₂ d₂ : PTm 1) (α β arch : ZT 1),
      let r := requiredRank s T v
      let m := h*v
      let u := h*r
      let V := selectedBlock H W m k u
      let Y := completeBasis H V m u
      let Q := determinant (gramMatrix H Y m) m
      let z := principalData a t B
      let A := valuationClearing z h
      let D := denominator s cutoffCoordinate T B
      let Ω := theory M x
      le one B ∈ Ω ∧ le one (clearing z A*h*r) ∈ Ω ∧
      symmetric H m ∈ Ω ∧ positivePivots H m ∈ Ω ∧ test Ω H W m k u ∧
      columnCap H W m k (ratio a₁ d₁) ∈ Ω ∧
      Fm.all (lt (var 0) (Syn.shift m) ⟶
        rationalLE (cell (Syn.shift H) (var 0) (var 0)) (Syn.shift (ratio a₂ d₂))) ∈ Ω ∧
      under a₁ d₁ D α ∈ Ω ∧ under a₂ d₂ D β ∈ Ω ∧
      zle (ZT.ofNat u*α + ZT.ofNat (PTm.monus m u)*β) (ZT.ofNat h*arch) ∈ Ω ∧
      stackBudget s T B (fieldDiscriminant s) Q h r v arch Ω
        (fun z _ U => U = coordinateRow z H V m h r)

def selectedNorms (y : PTm 1) : Prop :=
  poolNorms y fun Ω H W m k u => le u (selectedRank H W m k) ∈ Ω

theorem coordinate_of_selected_norms (y : PTm 1) (bound : selectedNorms y) :
    coordinateNorms y := by
  intro M x gen dom guard
  obtain ⟨B,H,W,k,h,v,a₁,d₁,a₂,d₂,α,β,arch,pos,rep,sym,piv,rank,
    cap,diag,left,right,total,budget⟩ := bound M x gen dom guard
  let a := (ordinary y).actual cutoff y
  let s := a.movingInputs
  let T := movingOrder a.tailOrder
  let r := requiredRank s T v
  let V := selectedBlock H W (h*v) k (h*r)
  have nil : Uses (theory M x) [] := by simp [Uses]
  have ctx := prepend sym (prepend piv (prepend rank (prepend cap nil)))
  have cols := independent_short_columns H W (h*v) k (h*r) (ratio a₁ d₁)
    (item ctx 0) (item ctx 1) (item ctx 2) (item ctx 3)
  exact ⟨B,H,V,h,r,v,a₁,d₁,a₂,d₂,α,β,arch,pos,rep,
    close (maximal M x) nil (required_rank_fits s T v),sym,piv,
    close (maximal M x) ctx cols.andE₁,close (maximal M x) ctx cols.andE₂,
    diag,left,right,total,budget⟩

theorem rh_of_selected_norms_at_cutoff (h : selectedNorms cutoff) : RHDerivable :=
  rh_of_coordinate_norms_at_cutoff (coordinate_of_selected_norms _ h)

theorem rh_of_selected_norms (first : selectedNorms cutoff) (_second : selectedNorms (two*cutoff)) :
    RHDerivable := rh_of_selected_norms_at_cutoff first

#print axioms required_rank_fits
#print axioms required_rank_least
#print axioms coordinate_of_selected_norms
#print axioms rh_of_selected_norms_at_cutoff
#print axioms rh_of_selected_norms

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
