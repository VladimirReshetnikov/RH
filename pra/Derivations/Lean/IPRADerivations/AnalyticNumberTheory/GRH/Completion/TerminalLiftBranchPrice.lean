import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.RationalReciprocalPower
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLiftBranchCost
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLiftGridPrice
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateJetMargin

/-! # Paying for the last restriction

Subtract the exceptional-prime allowance from the full exponent
using truncated subtraction. The reciprocal power supplies the
signed debit even when this difference vanishes. The remaining
logarithm pays for the integral branching matrix. -/

set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 54000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftBranchCost

open_ipra
open LeanProofs.IPRA.Analysis
open FinalLevelPlaceCount (fullCount)
open PrimeRemainderAdmissibleRanks (auxiliaryRank)
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces totalPlaceCount)
open PrimeRemainderCofinalPrincipalLevel (cutoffWithPrincipal)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open RationalLogarithmRate (under subst_under under_reciprocal_harmonic_monus)
open TerminalGainArchActualPrice (meshFloor)
open TerminalGainArchCofinal (level)
open TerminalGainCofinalSource (data)
open TerminalLiftCredit (adjusted price_positive)
open TerminalRateHeckeBudget (jet_mesh_room)
open TerminalRateJetPrice (diagramClocks)

variable {Γ : List (Fm PTm 1)} (s : Inputs) (x t B I : PTm 1)

def allowance :=
  fullCount s.leftModulus x * (data s x t one zero).lifts * pw (auxiliaryRank x) (num 8)

def degree := x * (data s x t one zero).base * totalPlaceCount x

def divisor := pw (level s x t I) (monus (degree s x t) (allowance s x t))

def expense := squaredCost (limit s x t B zero)

theorem branch_price (M L J : PTm 1)
    (srcF : Γ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Γ ⊢[PRAAx] source s.rightModulus s.twist)
    (six : Γ ⊢[PRAAx] dvd (num 6) s.leftModulus)
    (large : Γ ⊢[PRAAx] le (cutoffWithPrincipal s t) x)
    (hB : Γ ⊢[PRAAx] le one B)
    (mesh : Γ ⊢[PRAAx] le (meshFloor s x t) M)
    (clocks : Γ ⊢[PRAAx] diagramClocks s x t I M L)
    (hj : Γ ⊢[PRAAx] le one J) :
    let p := adjusted s x t B I M L
    Γ ⊢[PRAAx] under (expense s x t B) (divisor s x t I) J
      (TerminalLiftGrants.restrict x p.k p.f p.F p.P p.E p.debit J) := by
  intro p
  have places : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) x := le_trans (le_add_right _ _) large
  have room := jet_mesh_room s x t B zero one M srcF srcG six places hB mesh
  have hm := le_trans room.andE₁ room.andE₂.andE₁
  have hd := price_positive s x t B I M L srcF
  have base := logarithmic s x t B zero (p.E*p.F) srcF srcG six large hB hd
  have debit : Γ ⊢[PRAAx] p.debit ≐ p.E * degree s x t * p.P :=
    congrMul (mul_assoc _ _ _) (.eqRefl _)
  have scalar : Γ ⊢[PRAAx] under one (divisor s x t I) (p.E*p.F)
      (ZT.ofNat (p.E*(allowance s x t*p.P))-ZT.ofNat p.debit) := by
    ipra_rw [debit] using [subst_under]
    exact under_reciprocal_harmonic_monus (degree s x t) (allowance s x t) (E := p.E)
      (L := L) hd clocks.andE₂.andE₂.andE₁ hm clocks.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂.andE₁
  have r := restricted x J p.k p.f p.F p.P p.E p.debit (expense s x t B) one
    (divisor s x t I) hd hj base scalar
  ipra_rw [Common.mul_one_right] at r using [subst_under]
  exact r

#print axioms branch_price

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftBranchCost
