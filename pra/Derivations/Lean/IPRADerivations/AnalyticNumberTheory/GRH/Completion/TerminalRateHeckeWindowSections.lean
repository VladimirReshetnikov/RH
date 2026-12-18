import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateHeckeWindowKernel
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.SignedPrimeProjectionSections

/-! # Excluded columns from a finite family of tests

For each place in the supplied family, take the part of the
specified image killed by the test and orthogonal to the lift.
Concatenating these columns supplies the kernel input equations
and their width at both level primes. -/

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

def windowSections (O J : PTm 1) (U T h : PTm 2) (F : Projection.FlagData 2) (X : PTm 2) :=
  let x := cutoffCoordinate
  let b := cofinalBase s x t
  let a := auxiliaryRank x
  let f := fullCount s.leftModulus x
  let A := defectInput q₁ q₂ b a
  let H := classInput O (classOrder q₁ q₂ a f) J a f
  let o := data s x t B (level s x t D)
  let idx := fun u => atIndex (atIndex u)
  I.projection.sectionTests (idx (z.extent o)) (idx A) (idx H)
    (idx (defectFactor o.placeCount o.lifts)) (idx o.rank)
    (idx (twistCount a)) (idx z.clearing) U T h F X

theorem windowKernel_of_sections (O J : PTm 1) (U T h : PTm 2) (F : Projection.FlagData 2) (X : PTm 2)
    (a : Γ ⊢[PRAAx] I.windowSections s t B D z q₁ q₂ O J U T h F X) :
    Γ ⊢[PRAAx] I.windowKernel s t B D z q₁ q₂ O J
      (I.projection.excluded U T h) (h*I.projection.b) F X :=
  Projection.kernelFlags_of_sections a

#print axioms windowKernel_of_sections

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateHeckeBudget.PriceInputs
