import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryGramNorms
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryCeilings
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalDeterminantGramColumn

/-! # The two queries from one cap per column

The two caps of `OrdinaryQueryColumnNorms` are replaced by a cap for
each column. A term `a` and a term `d` in two variables give the cap
`a(i,y)/d(i,y)` of the column `i` of `L Y`, read in the frame; the
denominators are positive and the caps hold for every `i < m`
(`columnCaps` of the per-column Hadamard bound). The determinant `Q` of
`Yᵀ (Lᵀ D L) Y` is then at most the product of the caps, which is the
single natural fraction `natProd a m y / natProd d m y`.

`perColumnNorms` asks for the logarithmic price of that one fraction and
gives `gramNorms`; `perColumnCeilings` asks for one comparison of
natural numbers and gives `ceilingNorms y true`. Neither query is
discharged: the frame, the basis and the caps are inputs, and so are the
stack estimates. -/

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
open RationalGramColumnBound (ratioBody positiveDens natProd certified_column_ceiling)
open RationalGramDiagonal (positiveWeights certified)
open RationalGramFrame (framed)
open RationalRowSpanGaussianEmbedding (matrix)
open RowGramColumnHadamard (columnCaps)
open TerminalRateCeiling (under top bottom)
open TerminalRateClearing (denominator)
open TerminalDeterminantGramColumn (certified_column_under)

/-- The Gram query with the size bound replaced by one cap for each
column of `L Y`, the logarithmic price of the product of the caps, and
one comparison of that price with the archimedean exponent. -/
def perColumnNorms (y : PTm 1) : Prop :=
  let a := (ordinary y).actual cutoff y
  let t := a.tailOrder
  let s := a.movingInputs
  let T := movingOrder t
  ∀ (M : PRAModel) (x : M.V), Generated M x → dominates M x →
    M.tm.Holds (a.cofinalGuard t) ![x] →
    ∃ (w c g : PTm 2) (B L Y h r v p q : PTm 1) (α arch : ZT 1),
      let m := h*v
      let Q := determinant (gramMatrix (certified w L m p) Y m) m
      let D := denominator s cutoffCoordinate T B
      let z := principalData a t B
      let A := valuationClearing z h
      let Ω := theory M x
      le one B ∈ Ω ∧ le one (clearing z A*h*r) ∈ Ω ∧
      rankFraction s cutoffCoordinate T r v ∈ Ω ∧
      le one m ∈ Ω ∧ le one D ∈ Ω ∧ positiveWeights w m p ∈ Ω ∧
      nonzero (determinant L m) ∈ Ω ∧ nonzero (determinant Y m) ∈ Ω ∧
      positiveDens g m q ∈ Ω ∧
      columnCaps w (ratioBody c g) (framed (matrix L m m) Y m m) m m p q ∈ Ω ∧
      under (natProd c m q) (natProd g m q) D α ∈ Ω ∧
      zle α (ZT.ofNat h*arch) ∈ Ω ∧
      stackEstimates s T B (fieldDiscriminant s) Q h r v arch Ω

theorem gram_of_per_column_norms (y : PTm 1) (bound : perColumnNorms y) : gramNorms y := by
  intro M x gen dom guard
  obtain ⟨w,c,g,B,L,Y,h,r,v,p,q,α,arch,pos,rep,fit,hm,hD,hw,hL,hY,hg,caps,rate,hα,prices⟩ :=
    bound M x gen dom guard
  have metric := prepend hw (prepend hL (by simp [Uses] : Uses (theory M x) []))
  have nzH := close (maximal M x) metric
    (RationalGramDiagonal.certified_nonzero w L (h*v) p Prf.hyp0 Prf.hyp1)
  have ctx := prepend hm (prepend hD (prepend hw (prepend hL (prepend hY (prepend hg
    (prepend caps (prepend rate (prepend hα
    (by simp [Uses] : Uses (theory M x) [])))))))))
  have both := certified_column_under w c g L Y (h*v) p q _ α (ZT.ofNat h*arch)
    (item ctx 0) (item ctx 1) (item ctx 2) (item ctx 3) (item ctx 4) (item ctx 5)
    (item ctx 6) (item ctx 7) (item ctx 8)
  exact ⟨B,certified w L (h*v) p,Y,h,r,v,arch,pos,rep,nzH,hY,fit,
    close (maximal M x) ctx both.andE₂,prices⟩

theorem rh_of_per_column_norms_at_cutoff (h : perColumnNorms cutoff) : RHDerivable :=
  rh_of_gram_norms_at_cutoff (gram_of_per_column_norms _ h)

theorem rh_of_per_column_norms (first : perColumnNorms cutoff) (_second : perColumnNorms (two*cutoff)) :
    RHDerivable := rh_of_per_column_norms_at_cutoff first

/-- The reserved ceiling query with the norm taken to be the same Gram
determinant, and its comparison replaced by one comparison of natural
numbers for the product of the per-column caps. -/
def perColumnCeilings (y : PTm 1) : Prop :=
  let a := (ordinary y).actual cutoff y
  let t := a.tailOrder
  let s := a.movingInputs
  let T := movingOrder t
  ∀ (M : PRAModel) (x : M.V), Generated M x → dominates M x →
    M.tm.Holds (a.cofinalGuard t) ![x] →
    ∃ (w c g : PTm 2) (B L Y h r v p q : PTm 1),
      let m := h*v
      let Q := determinant (gramMatrix (certified w L m p) Y m) m
      let D := denominator s cutoffCoordinate T B
      let num := ZT.ofNat h*maximumHeight a t B Q h r v-ZT.ofNat one
      let z := principalData a t B
      let A := valuationClearing z h
      let Ω := theory M x
      le one B ∈ Ω ∧ le one (clearing z A*h*r) ∈ Ω ∧
      rankFraction s cutoffCoordinate T r v ∈ Ω ∧
      le one m ∈ Ω ∧ positiveWeights w m p ∈ Ω ∧
      nonzero (determinant L m) ∈ Ω ∧ nonzero (determinant Y m) ∈ Ω ∧
      positiveDens g m q ∈ Ω ∧
      columnCaps w (ratioBody c g) (framed (matrix L m m) Y m m) m m p q ∈ Ω ∧
      le (natProd c m q*bottom D num) (top D num*natProd g m q) ∈ Ω

theorem ceiling_of_per_column_ceilings (y : PTm 1) (bound : perColumnCeilings y) :
    ceilingNorms y true := by
  intro M x gen dom guard
  obtain ⟨w,c,g,B,L,Y,h,r,v,p,q,pos,rep,fit,hm,hw,hL,hY,hg,caps,cross⟩ :=
    bound M x gen dom guard
  have ctx := prepend hm (prepend hg (prepend hw (prepend hL (prepend hY (prepend caps
    (prepend cross (by simp [Uses] : Uses (theory M x) [])))))))
  have both := certified_column_ceiling w c g L Y (h*v) p q _ _
    (item ctx 0) (item ctx 1) (item ctx 2) (item ctx 3) (item ctx 4) (item ctx 5) (item ctx 6)
  exact ⟨B,determinant (gramMatrix (certified w L (h*v) p) Y (h*v)) (h*v),h,r,v,pos,rep,
    close (maximal M x) ctx both.andE₁,fit,close (maximal M x) ctx both.andE₂⟩

theorem rh_of_per_column_ceilings_at_cutoff (h : perColumnCeilings cutoff) : RHDerivable :=
  rh_of_reserved_ceilings_at_cutoff (ceiling_of_per_column_ceilings _ h)

theorem rh_of_per_column_ceilings (first : perColumnCeilings cutoff)
    (_second : perColumnCeilings (two*cutoff)) :
    RHDerivable := rh_of_per_column_ceilings_at_cutoff first

#print axioms gram_of_per_column_norms
#print axioms rh_of_per_column_norms_at_cutoff
#print axioms rh_of_per_column_norms
#print axioms ceiling_of_per_column_ceilings
#print axioms rh_of_per_column_ceilings_at_cutoff
#print axioms rh_of_per_column_ceilings

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
