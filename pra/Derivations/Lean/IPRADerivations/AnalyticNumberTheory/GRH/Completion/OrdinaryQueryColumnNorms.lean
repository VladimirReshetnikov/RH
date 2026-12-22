import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryGramNorms
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryCeilings
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalDeterminantGramCap
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalGramCeiling

/-! # The two queries from caps on the columns of one frame

The metric of each query is `Lᵀ D L`, the Gram matrix of the weighted
frame `L`. The size of its Gram determinant is then controlled by two
caps on the weighted squared norms of the columns of `L Y`: the first
`h·r` of them are short, the others are auxiliary. Hadamard's bound
gives `|Q| ≤ (a/b)^(h·r) · (c/e)^(h·v-h·r)` for the determinant `Q` of
`Yᵀ (Lᵀ D L) Y`, and `Q ≠ 0` when the weights are positive and `L` and
`Y` are nonsingular.

`columnNorms` asks for this data with the logarithmic prices of the two
caps and one comparison of their sum with the archimedean exponent; it
gives `gramNorms`. `columnCeilings` asks for the same data with one
comparison of natural numbers in place of the prices; it gives
`ceilingNorms y true`. Neither query is discharged: the frame, the
basis and the caps are inputs, and so are the stack estimates. -/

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
open RationalDeterminantGramMatrix (gramMatrix)
open RationalGramBound (ratio)
open RationalGramCeiling (certified_ceiling)
open RationalGramDiagonal (positiveWeights certified certified_nonzero)
open RationalGramFrame (framed)
open RationalRowSpanGaussianEmbedding (matrix)
open TerminalRowGramMixedHadamard (shortColumns auxiliaryColumns)
open TerminalRateCeiling (under top bottom)
open TerminalRateClearing (denominator)
open TerminalDeterminantGramCap (certified_under)

/-- The Gram query with the size bound replaced by two column caps,
their logarithmic prices, and one comparison of the prices with the
archimedean exponent. -/
def columnNorms (y : PTm 1) : Prop :=
  let a := (ordinary y).actual cutoff y
  let t := a.tailOrder
  let s := a.movingInputs
  let T := movingOrder t
  ∀ (M : PRAModel) (x : M.V), Generated M x → dominates M x →
    M.tm.Holds (a.cofinalGuard t) ![x] →
    ∃ (w : PTm 2) (B L Y h r v p c₁ d₁ c₂ d₂ : PTm 1) (α β arch : ZT 1),
      let m := h*v
      let Q := determinant (gramMatrix (certified w L m p) Y m) m
      let D := denominator s cutoffCoordinate T B
      let z := principalData a t B
      let A := valuationClearing z h
      let Ω := theory M x
      le one B ∈ Ω ∧ le one (clearing z A*h*r) ∈ Ω ∧
      rankFraction s cutoffCoordinate T r v ∈ Ω ∧
      le one m ∈ Ω ∧ le one D ∈ Ω ∧ le (h*r) m ∈ Ω ∧ positiveWeights w m p ∈ Ω ∧
      nonzero (determinant L m) ∈ Ω ∧ nonzero (determinant Y m) ∈ Ω ∧
      shortColumns w (framed (matrix L m m) Y m m) m (h*r) p (ratio c₁ d₁) ∈ Ω ∧
      auxiliaryColumns w (framed (matrix L m m) Y m m) m m (h*r) p (ratio c₂ d₂) ∈ Ω ∧
      under c₁ d₁ D α ∈ Ω ∧ under c₂ d₂ D β ∈ Ω ∧
      zle (ZT.ofNat (h*r)*α+ZT.ofNat (monus m (h*r))*β) (ZT.ofNat h*arch) ∈ Ω ∧
      stackEstimates s T B (fieldDiscriminant s) Q h r v arch Ω

theorem gram_of_column_norms (y : PTm 1) (bound : columnNorms y) : gramNorms y := by
  intro M x gen dom guard
  obtain ⟨w,B,L,Y,h,r,v,p,c₁,d₁,c₂,d₂,α,β,arch,pos,rep,fit,hm,hD,hs,hw,hL,hY,short,aux,
    left,right,sum,prices⟩ := bound M x gen dom guard
  have metric := prepend hw (prepend hL (by simp [Uses] : Uses (theory M x) []))
  have nzH := close (maximal M x) metric (certified_nonzero w L (h*v) p Prf.hyp0 Prf.hyp1)
  have ctx := prepend hm (prepend hD (prepend hs (prepend hw (prepend hL (prepend hY
    (prepend short (prepend aux (prepend left (prepend right (prepend sum
    (by simp [Uses] : Uses (theory M x) [])))))))))))
  have rate := close (maximal M x) ctx
    (certified_under w L Y (h*v) (h*r) p c₁ d₁ c₂ d₂ _ α β (ZT.ofNat h*arch)
      (item ctx 0) (item ctx 1) (item ctx 2) (item ctx 3) (item ctx 4) (item ctx 5)
      (item ctx 6) (item ctx 7) (item ctx 8) (item ctx 9) (item ctx 10)).andE₂
  exact ⟨B,certified w L (h*v) p,Y,h,r,v,arch,pos,rep,nzH,hY,fit,rate,prices⟩

theorem rh_of_column_norms_at_cutoff (h : columnNorms cutoff) : RHDerivable :=
  rh_of_gram_norms_at_cutoff (gram_of_column_norms _ h)

theorem rh_of_column_norms (first : columnNorms cutoff) (_second : columnNorms (two*cutoff)) :
    RHDerivable := rh_of_column_norms_at_cutoff first

/-- The reserved ceiling query with the norm taken to be the Gram
determinant of the same frame, and its comparison replaced by one
comparison of natural numbers for the product of the two caps. -/
def columnCeilings (y : PTm 1) : Prop :=
  let a := (ordinary y).actual cutoff y
  let t := a.tailOrder
  let s := a.movingInputs
  let T := movingOrder t
  ∀ (M : PRAModel) (x : M.V), Generated M x → dominates M x →
    M.tm.Holds (a.cofinalGuard t) ![x] →
    ∃ (w : PTm 2) (B L Y h r v p c₁ d₁ c₂ d₂ : PTm 1),
      let m := h*v
      let k := h*r
      let Q := determinant (gramMatrix (certified w L m p) Y m) m
      let D := denominator s cutoffCoordinate T B
      let num := ZT.ofNat h*maximumHeight a t B Q h r v-ZT.ofNat one
      let z := principalData a t B
      let A := valuationClearing z h
      let Ω := theory M x
      le one B ∈ Ω ∧ le one (clearing z A*h*r) ∈ Ω ∧
      rankFraction s cutoffCoordinate T r v ∈ Ω ∧
      le one m ∈ Ω ∧ le k m ∈ Ω ∧ le one d₁ ∈ Ω ∧ le one d₂ ∈ Ω ∧
      positiveWeights w m p ∈ Ω ∧
      nonzero (determinant L m) ∈ Ω ∧ nonzero (determinant Y m) ∈ Ω ∧
      shortColumns w (framed (matrix L m m) Y m m) m k p (ratio c₁ d₁) ∈ Ω ∧
      auxiliaryColumns w (framed (matrix L m m) Y m m) m m k p (ratio c₂ d₂) ∈ Ω ∧
      le (pw c₁ k*pw c₂ (monus m k)*bottom D num)
        (top D num*(pw d₁ k*pw d₂ (monus m k))) ∈ Ω

theorem ceiling_of_column_ceilings (y : PTm 1) (bound : columnCeilings y) :
    ceilingNorms y true := by
  intro M x gen dom guard
  obtain ⟨w,B,L,Y,h,r,v,p,c₁,d₁,c₂,d₂,pos,rep,fit,hm,hs,hb,he,hw,hL,hY,short,aux,cross⟩ :=
    bound M x gen dom guard
  have ctx := prepend hm (prepend hs (prepend hb (prepend he (prepend hw (prepend hL
    (prepend hY (prepend short (prepend aux (prepend cross
    (by simp [Uses] : Uses (theory M x) []))))))))))
  have both := certified_ceiling w L Y (h*v) (h*r) p c₁ d₁ c₂ d₂ _ _
    (item ctx 0) (item ctx 1) (item ctx 2) (item ctx 3) (item ctx 4) (item ctx 5)
    (item ctx 6) (item ctx 7) (item ctx 8) (item ctx 9)
  exact ⟨B,determinant (gramMatrix (certified w L (h*v) p) Y (h*v)) (h*v),h,r,v,pos,rep,
    close (maximal M x) ctx both.andE₁,fit,close (maximal M x) ctx both.andE₂⟩

theorem rh_of_column_ceilings_at_cutoff (h : columnCeilings cutoff) : RHDerivable :=
  rh_of_reserved_ceilings_at_cutoff (ceiling_of_column_ceilings _ h)

theorem rh_of_column_ceilings (first : columnCeilings cutoff) (_second : columnCeilings (two*cutoff)) :
    RHDerivable := rh_of_column_ceilings_at_cutoff first

#print axioms gram_of_column_norms
#print axioms rh_of_column_norms_at_cutoff
#print axioms rh_of_column_norms
#print axioms ceiling_of_column_ceilings
#print axioms rh_of_column_ceilings_at_cutoff
#print axioms rh_of_column_ceilings

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
