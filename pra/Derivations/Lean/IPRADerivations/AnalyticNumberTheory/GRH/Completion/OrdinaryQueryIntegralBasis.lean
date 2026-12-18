import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryIntegralOrbit

/-! # Install a rational coset basis of bounded denominator

The ambient rank in the Bessel tables puts the chain before the extra
coordinates. The query uses the opposite summation order. Convert that
dimension before realifying the new table. -/

set_option autoImplicit false
set_option maxHeartbeats 1350000
set_option maxRecDepth 42000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded.GaussianWitness

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded
open GaussianMatrixEnergy (columnGram subst_columnGram)
open GaussianRationalSyntheticBounds (natCode)
open NearRowsCofinal (cutoffCoordinate)
open OrdinaryInvolutionQueryRule (Request)
open PrimeRemainderAdmissibleRanks (nearRank)
open RationalIntegralBlocks (integerRect subst_integerRect)
open RationalLocalInversion (scaleMat subst_scaleMat)
open RationalRowSpanGaussianEmbedding (matrix subst_matrix)
open SpreadBesselScale (sourceRank)
open SpreadDualVolume (dimension)
open SpreadLinkChosenPrime (rank)
open SpreadSplit.Bessel (selectedRange subst_selectedRange)

variable {Γ : List (Fm PTm 1)} (u : GaussianWitness) (r : Request) (A d : PTm 1)

private theorem resize {A d s q p ρ k f t : PTm 1}
    (h : let M := Simultaneous.total q p (dimension ρ k) f
         let W := matrix A M s
         Γ ⊢[PRAAx] integerRect (scaleMat (natCode d) A M s) M s ⋏ columnGram W M s ⋏
           selectedRange cosetTest W s q p ρ k f t) :
    let N := Simultaneous.total q p (k+(two*ρ+one)) f
    let W := matrix A N s
    Γ ⊢[PRAAx] integerRect (scaleMat (natCode d) A N s) N s ⋏ columnGram W N s ⋏
      selectedRange cosetTest W s q p ρ k f t := by
  dsimp only
  ipra_rw [add_comm k (two*ρ+one)] using [subst_integerRect,subst_scaleMat,Simultaneous.subst_total,
    subst_columnGram,subst_selectedRange,subst_matrix]
  exact h

private theorem install (t : PTm 1) (hd : Γ ⊢[PRAAx] le one d)
    (h : let e := querySpan r u.data.projection.span
         let ρ := rank (nearRank cutoffCoordinate)
         let k := sourceRank cutoffCoordinate
         let M := Simultaneous.total e.q e.p (dimension ρ k) e.f
         let W := matrix A M u.s
         Γ ⊢[PRAAx] integerRect (scaleMat (natCode d) A M u.s) M u.s ⋏ columnGram W M u.s ⋏
           selectedRange cosetTest W u.s e.q e.p ρ k e.f t) :
    let N := (querySpan r u.data.projection.span).N
    let v := u.withBasis (matrix A N u.s) u.s
    let e := querySpan r v.data.projection.span
    let ρ := rank (nearRank cutoffCoordinate)
    let k := sourceRank cutoffCoordinate
    Γ ⊢[PRAAx] le one d ⋏ v.hasDenominator r d ⋏ columnGram v.W e.N v.s ⋏
      selectedRange cosetTest v.W v.s e.q e.p ρ k e.f t := by
  intro N v e ρ k
  have a := resize (A := A) (d := d) (s := u.s) (q := e.q) (p := e.p) (ρ := ρ) (k := k)
    (f := e.f) (t := t) h
  exact .andI hd (.andI (u.denominator_withBasis r A d a.andE₁) a.andE₂)

theorem denominator_of_basis (hd : Γ ⊢[PRAAx] le one d)
    (h : let e := querySpan r u.data.projection.span
         let ρ := rank (nearRank cutoffCoordinate)
         let k := sourceRank cutoffCoordinate
         let N := Simultaneous.total e.q e.p (dimension ρ k) e.f
         let s := (u.cosetSource r).s
         let W := matrix A N s
         Γ ⊢[PRAAx] integerRect (scaleMat (natCode d) A N s) N s ⋏ columnGram W N s ⋏
           selectedRange cosetTest W s e.q e.p ρ k e.f (u.selectedData r)) :
    Γ ⊢[PRAAx] u.denominatorTests r A d :=
  (u.cosetSource r).install r A d (u.selectedData r) hd h

#print axioms denominator_of_basis

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded.GaussianWitness
