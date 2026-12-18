import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateHeckeWindowSections
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.SignedPrimeProjectionRowSpan

/-! # Row extension form of the two-prime projection bound

The same data give the original section tests and the version using
integral lifts of rows. The proof supplies the conversion both ways. -/

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 37000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateHeckeBudget.PriceInputs

open_ipra
open FinalLevelPlaceCount (fullCount)
open NearRowsCofinal (cutoffCoordinate)
open PrimeRemainderAdmissibleRanks (auxiliaryRank)
open PrimeRemainderCofinalPrincipalLevel (cofinalBase)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open SignedPrimeHeight (Projection atIndex)
open TerminalGainArchCofinal (level)
open TerminalGainCofinalSource (data)
open TerminalLocalHeight (Chart)

variable {Γ : List (Fm PTm 1)}
variable (I : PriceInputs) (s : Inputs) (t B D : PTm 1)
  (z : Chart) (q₁ q₂ : PTm 1)

def windowRowSpan (O J : PTm 1) (U T h : PTm 2) (F : Projection.FlagData 2) (X : PTm 2) :=
  let x := cutoffCoordinate
  let b := cofinalBase s x t
  let a := auxiliaryRank x
  let f := fullCount s.leftModulus x
  let A := defectInput q₁ q₂ b a
  let H := classInput O (classOrder q₁ q₂ a f) J a f
  let o := data s x t B (level s x t D)
  let idx := fun u => atIndex (atIndex u)
  I.projection.rowSpanTests (idx (z.extent o)) (idx A) (idx H)
    (idx (defectFactor o.placeCount o.lifts)) (idx o.rank)
    (idx (twistCount a)) (idx z.clearing) U T h F X

theorem windowSections_of_rowSpan (O J : PTm 1) (U T h : PTm 2) (F : Projection.FlagData 2) (X : PTm 2)
    (a : Γ ⊢[PRAAx] I.windowRowSpan s t B D z q₁ q₂ O J U T h F X) :
    Γ ⊢[PRAAx] I.windowSections s t B D z q₁ q₂ O J U T h F X :=
  Projection.sectionTests_of_rows a

theorem windowRowSpan_of_sections (O J : PTm 1) (U T h : PTm 2) (F : Projection.FlagData 2) (X : PTm 2)
    (a : Γ ⊢[PRAAx] I.windowSections s t B D z q₁ q₂ O J U T h F X) :
    Γ ⊢[PRAAx] I.windowRowSpan s t B D z q₁ q₂ O J U T h F X :=
  Projection.rowSpanTests_of_sections a

theorem windowKernel_of_rowSpan (O J : PTm 1) (U T h : PTm 2) (F : Projection.FlagData 2) (X : PTm 2)
    (a : Γ ⊢[PRAAx] I.windowRowSpan s t B D z q₁ q₂ O J U T h F X) :
    Γ ⊢[PRAAx] I.windowKernel s t B D z q₁ q₂ O J
      (I.projection.excluded U T h) (h*I.projection.b) F X :=
  I.windowKernel_of_sections s t B D z q₁ q₂ O J U T h F X
    (I.windowSections_of_rowSpan s t B D z q₁ q₂ O J U T h F X a)

#print axioms windowSections_of_rowSpan
#print axioms windowRowSpan_of_sections
#print axioms windowKernel_of_rowSpan

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateHeckeBudget.PriceInputs
