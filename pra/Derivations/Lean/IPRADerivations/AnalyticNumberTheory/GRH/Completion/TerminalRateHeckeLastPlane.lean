import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateHeckeLastJet
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateHeckePlaneBalance
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.SignedPrimeDyadicPlane

/-! # The two constant comparison columns at the last lift

Compute the prime charge at the common level factor and the maximal
dyadic numerator. This bound no longer involves either a pair or a
lift index. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 30000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateHeckeBudget.PriceInputs

open_ipra
open LeanProofs.IPRA.Analysis.RationalProductValues (pairedOrder)
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded.Simultaneous (subst_total)
open FinalLevelPlaceCount (fullCount)
open FlatRows (clamped levelFactor jetDigits dyadicRows lastDigits last_digits)
open NearRowsCofinal (cutoffCoordinate)
open PrimePowerDyadic (mixed allowance subst_mixed subst_allowance)
open PrimeRemainderAdmissibleRanks (auxiliaryRank)
open PrimeRemainderCofinalPrincipalLevel (cofinalBase)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open SignedGammaWindowSelection.Grid (scalarAt)
open SignedPrimeHeight (Scale Projection atIndex indexed pull)
open TerminalDeterminantProduct (primeMajorant)
open TerminalGainArchCofinal (level)
open TerminalGainCofinalSource (data)
open TerminalLocalHeight (Chart)

variable {Γ : List (Fm PTm 1)} (s : Inputs) (t B D : PTm 1)
  (z : Chart) (q p O J : PTm 1)

def clockCharge :=
  let x := cutoffCoordinate
  let o := data s x t B (level s x t D)
  let a := auxiliaryRank x
  let f := fullCount s.leftModulus x
  let A := defectInput q p (cofinalBase s x t) a
  let H := classInput O (classOrder q p a f) J a f
  mixed (z.extent o) A H (defectFactor o.placeCount o.lifts) o.rank (twistCount a) z.clearing

def clockReference :=
  let o := data s cutoffCoordinate t B (level s cutoffCoordinate t D)
  allowance (z.extent o) (pairedOrder q p (num 4)) z.clearing z.clearing

def clockLevel :=
  let a := auxiliaryRank cutoffCoordinate
  flatFactor q p a (fullCount s.leftModulus cutoffCoordinate) (clamped a)

def lastPlane (j : PTm 1) :=
  let o := data s cutoffCoordinate t B (level s cutoffCoordinate t D)
  Projection.dyadicColumn (clockCharge s t B D z q p O J) (clockReference s t B D z q p)
    z.clearing (clockLevel s q p) j (quo o.rank two) (num 5*o.lifts)

theorem last_plane (S : Scale) (u b w Y M L V E : PTm 1)
    (ht : Γ ⊢[PRAAx] le one (S.U*S.F)) :
    let x := cutoffCoordinate
    let o := data s x t B (level s x t D)
    let A := dyadicRows s x q p S u b w Y M L V E
    let j := lastDigits s x S u b w Y M L V E o.lifts
    indexed Γ o.lifts ⊢[PRAAx] primeMajorant (pull (lastPlane s t B D z q p O J j))
      (planeColumns A s t B D z q p O J) S.index.N := by
  intro x o A j
  have c : atIndex (clockCharge s t B D z q p O J) = windowCharge s t B D z q p O J := by
    unfold clockCharge windowCharge atIndex scalarAt
    rw [subst_mixed]
  have r : atIndex (clockReference s t B D z q p) = windowReference s t B D z q p := by
    unfold clockReference windowReference atIndex scalarAt
    rw [subst_allowance]
  have a : atIndex (clockLevel s q p) = levelFactor s x q p := by
    simp only [clockLevel,levelFactor,x,flatFactor,clamped,atIndex,scalarAt,
      subst_total,PTm.subst_monus,pw,subst_ap2,PTm.subst_num,PTm.subst_mul]
  have k : atIndex (num 5*o.lifts) = num 5*atIndex o.lifts := by
    rw [atIndex,scalarAt,PTm.subst_mul,PTm.subst_num]; rfl
  have high := last_digits s x S u b w Y M L V E o.lifts ht
  have h := Projection.dyadic_column_le (clockCharge s t B D z q p O J)
    (clockReference s t B D z q p) z.clearing (clockLevel s q p) j (quo o.rank two)
    (num 5*o.lifts) S.index.N (jetDigits s x S u b w Y M L V E) high
  rw [c,r,a,k] at h
  exact h

#print axioms last_plane

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateHeckeBudget.PriceInputs
