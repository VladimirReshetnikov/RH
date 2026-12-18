import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateHeckeLastPlane
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateHeckeResidualClock

/-! # The residual volume inequality at the last lift

The clock and the volume residual are constant across lifts. Test the
comparison at the largest lift number and transport its price down to
each actual index. -/

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 36000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateHeckeBudget.PriceInputs

open_ipra
open LeanProofs.IPRA.Analysis.GammaEulerMesh (factorial_positive)
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open FinalLevelPlaceCount (fullCount)
open FinalLevelTargetPower (levelPower)
open NearRowsCofinal (cutoffCoordinate)
open PrimeRemainderAdmissibleRanks (auxiliaryRank)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open PrimeRemainderPlaceWeights (offWeight)
open SignedGammaWindowSelection.Grid (scalarAt)
open SignedPrimeHeight (Scale atIndex atIndexZ indexed index_column plainColumn residualBudget
  residualBudget_index residualBudget_mono)
open TerminalGainArchCofinal (level)
open TerminalGainCofinalSource (data)
open TerminalLocalHeight (Chart)
open TerminalRateClearing (denominator)
open TerminalRateDirection (periodAt)

variable {Γ : List (Fm PTm 1)} (s : Inputs) (t B D : PTm 1)
  (z : Chart) (V : PTm 2) (n v q p O J M L e N : PTm 1)

def lastClock :=
  let x := cutoffCoordinate
  let o := data s x t B (level s x t D)
  let K := denominator s x t B
  let E := levelPower (fullCount s.leftModulus x)
  let T := fact o.far*E*fact L
  let S := scale o z K E M L
  let j := FlatRows.lastDigits s x S (length o.places) o.base (offWeight x o.far o.base)
    (fact o.far) M L (periodAt s x t D M L) E o.lifts
  let β := budget K T o.lifts o.rank (TerminalAmountReserve.level s x t B)
  let R := ZT.ofNat (v*(num 3*arch T o.placeCount o.lifts o.base+auxiliaryRank x*β))
  residualBudget S (plainColumn V q p n v e N) (lastPlane s t B D z q p O J j) v R

theorem residual_of_last
    (hf : Γ ⊢[PRAAx] le one (fullCount s.leftModulus cutoffCoordinate))
    (h : Γ ⊢[PRAAx] lastClock s t B D z V n v q p O J M L e N) :
    let o := data s cutoffCoordinate t B (level s cutoffCoordinate t D)
    indexed Γ o.lifts ⊢[PRAAx] residualClock s t B D z V n v q p O J M L e N := by
  intro o
  let x := cutoffCoordinate
  let E := levelPower (fullCount s.leftModulus x)
  let S := scale o z (denominator s x t B) E M L
  have ht : Γ ⊢[PRAAx] le one (S.U*S.F) := Common.one_le_mul _ _
    (Common.one_le_mul _ _ (factorial_positive o.far) (Common.one_le_mul _ _ Common.one_le_two hf))
    (factorial_positive L)
  have plane := last_plane s t B D z q p O J S (length o.places) o.base
    (offWeight x o.far o.base) (fact o.far) M L (periodAt s x t D M L) E ht
  dsimp only [lastClock] at h
  have indexedPrice := residualBudget_index o.lifts h
  have read (T f m b a β : PTm 1) :
      atIndexZ (ZT.ofNat (v*(num 3*arch T f m b+a*β))) =
      ZT.ofNat (atIndex v*(num 3*arch (atIndex T) (atIndex f) (atIndex m) (atIndex b)+
        atIndex a*atIndex β)) := by
    simp only [atIndexZ,atIndex,scalarAt,ZT.subst_ofNat,PTm.subst_mul,
      PTm.subst_add,PTm.subst_num,subst_arch]
  rw [read] at indexedPrice
  exact residualBudget_mono (s := S.index) (index_column M L) plane indexedPrice

#print axioms residual_of_last

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateHeckeBudget.PriceInputs
