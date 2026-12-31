import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLiftCyclicInput
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLiftSettled

/-! # A lift with the cyclic source included in its column price

The cyclic numerator is part of the determinant's existing source
allowance. Use it to set the initial rate before choosing any vectors.
The resulting lift still satisfies the determinant column inequality. -/

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 33000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftCredit

open_ipra
open LeanProofs.IPRA.Analysis.Products (fact)
open FinalLevelPlaceCount (fullCount full_count_eq)
open FinalLevelTargetPower (levelPower)
open NearRowsCofinal (cutoffCoordinate)
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces totalPlaceCount)
open PrimeRemainderHarmonicBound (logNum)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open TerminalDeterminantProduct (columnPrice)
open TerminalGainArchCofinal (level)
open TerminalGainCofinalSource (data)
open TerminalLiftSettled (Price actual settled_with)
open TerminalRateClearing (denominator)
open TerminalRateCyclicSourceCap (inputPrice)
open TerminalRateDirectionBalance (diagram branch)
open TerminalRateProjectionAllowance (sourceAllowance)

variable {Γ : List (Fm PTm 1)}

def charged (s : Inputs) (x t B I M L : PTm 1) : Price :=
  {actual s x t B I M L with credit := some (inputPrice s x t M L).pos}

theorem charged_paid (s : Inputs) (x t B I M L u : PTm 1)
    (sources : Γ ⊢[PRAAx] source s.leftModulus s.twist ⋏ source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) x) (hB : Γ ⊢[PRAAx] le one B) :
    Γ ⊢[PRAAx] (charged s x t B I M L).paid u :=
  settled_with s x t B I M L u (some (inputPrice s x t M L).pos) sources large hB

private theorem within_source (D E F R O f g a A debit : PTm 1) (C : ZT 1)
    (eq : Γ ⊢[PRAAx] f ≐ g)
    (h : Γ ⊢[PRAAx] zle (ZT.ofNat (E*F)*C)
      (ZT.ofNat D*(ZT.ofNat (R+num 13*E*g*a*A+E*O)-ZT.ofNat debit))) :
    Γ ⊢[PRAAx] zle (ZT.ofNat (E*F)*C)
      (ZT.ofNat D*(ZT.ofNat (R+E*(O+sourceAllowance f a A))-ZT.ofNat debit)) := by
  unfold sourceAllowance
  ipra_zle zsl h + 7*𝔞 (D*E*f*a*A) with 𝔞 (num 13*D*E*a*A)*natEq eq

theorem charged_column (s : Inputs) (t B I M L u : PTm 1)
    (hq : Γ ⊢[PRAAx] le one s.leftModulus) (six : Γ ⊢[PRAAx] dvd (num 6) s.leftModulus)
    (h : Γ ⊢[PRAAx] (charged s cutoffCoordinate t B I M L).paid u) :
    Γ ⊢[PRAAx] columnPrice s t B I M L (charged s cutoffCoordinate t B I M L).rate := by
  let x := cutoffCoordinate
  let p := level s x t I
  let z := data s x t B p
  let f := fullCount s.leftModulus x
  let E := levelPower f
  let F := fact L
  let P := logNum M F p
  exact within_source (denominator s x t B) E F (diagram s x t B I M L)
    (branch x z.lifts f F P) f z.placeCount (x*z.base) (logNum M F z.base)
    (E*(x*z.base)*totalPlaceCount x*P) _ (full_count_eq _ _ hq six) h.andE₁

#print axioms charged_paid
#print axioms charged_column

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftCredit
