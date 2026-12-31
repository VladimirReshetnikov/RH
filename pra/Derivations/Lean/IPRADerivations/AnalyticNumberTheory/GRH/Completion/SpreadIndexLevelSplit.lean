import IPRADerivations.Analysis.Trigonometry.Cyclic.FiniteFourier.CyclotomicSplitProjection
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexLevelProjection

/-! # A cyclotomic coordinate at the selected level

Given an integral numerator column in the power basis, compute the
different on the branch where β is nilpotent. The level test yields
a principal quotient for each original entry times the conductor.
Identifying the numerator column with moved finite data is separate. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 26000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedIndex

open_ipra
open LeanProofs.IPRA.Algebra
open LeanProofs.IPRA.Analysis.FiniteFourier (splitLaw split_projection)
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalPrincipalLevel (cofinalBase windowWidth)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open PrimeWindowSupplyCofinal (cutoffWithSupply)
open PrimeWindowTowerFinalSubstitution (supplyThreshold)
open PrincipalLevelModulus (progressionModulus)
open PrincipalLevelComputedNorm (principalProduct)
open PrincipalLevelSplitRoot (formConstant)
open PrincipalLevelOrder (piM order_data)

variable {Γ : List (Fm PTm 1)} (s : Inputs) (x t : PTm 1)

def levelSplit (f g : ZB) (k H y j i : PTm 1) :=
  let d := s.twist
  let Q := progressionModulus s.leftModulus d x
  let b := cofinalBase s x t
  let W := windowWidth s x t
  splitLaw f g k (formConstant d) H (principalProduct d Q b W) y j i (piM d Q b W)

theorem level_split (f g : ZB) (k H y j i : PTm 1)
    (left : s.leftModulus = num 18480)
    (src : Γ ⊢[PRAAx] source s.leftModulus s.twist ⋏ source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithSupply supplyThreshold s t) x)
    (div : Γ ⊢[PRAAx] dvd s.leftModulus (two*(s.twist+one)))
    (hh : Γ ⊢[PRAAx] le one H) :
    Γ ⊢[PRAAx] levelSplit s x t f g k H y j i := by
  have a := level_inputs s x t left src large div
  have pair := order_data _ _ _ _ a.andE₁ a.andE₂.andE₁ a.andE₂.andE₂
  dsimp only at pair
  ipra_rcases pair as ⟨hp,hq,hlt,hm,_,hc,disc,hn⟩
  exact split_projection f g k _ H _ y j i _ _ _ _ _ hm hh hn
    (QuadraticCoprime.bezout _ _ _ _ _ hp hq hlt hn) (QuadraticCoprime.inverse_negative _ _ _ disc hc)

theorem level_split_closed (f g : ZB) (k H y j i : PTm 1)
    (left : s.leftModulus = num 18480) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 1
      ((source s.leftModulus s.twist ⋏ source s.rightModulus s.twist) ⋏
        le (cutoffWithSupply supplyThreshold s t) x ⋏ dvd s.leftModulus (two*(s.twist+one)) ⋏
        le one H ⟶ levelSplit s x t f g k H y j i) :=
  closeUniv 1 (.impI (level_split s x t f g k H y j i left
    Prf.hyp0.andE₁ Prf.hyp0.andE₂.andE₁ Prf.hyp0.andE₂.andE₂.andE₁ Prf.hyp0.andE₂.andE₂.andE₂))

#print axioms level_split
#print axioms level_split_closed

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedIndex
