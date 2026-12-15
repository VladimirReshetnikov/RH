import IPRADerivations.Algebra.FiniteSeries.LogWeightLeading
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaLogProjection
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaProjectedDilation
import IPRADerivations.Algebra.DividedPowers.ProjectedLogLeading

/-! # The projected leading logarithmic coefficient

The modified inverse velocity retains constant coefficient one.
Clearing the leading denominator in the source modulus before
projection identifies the inert coefficient as minus the row of X
at degree p−1. No condition on the exceptional digit is needed here. -/

set_option autoImplicit false
set_option maxHeartbeats 1550000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open Primes (prime)
open Coefficients
open HeckeColengthResidueSums (scalarVector)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open LeanProofs.IPRA.Analysis.RationalArithmetic (select_zero)

variable {n : ℕ} {Γ : List (Fm PTm n)}

open LeanProofs.IPRA.Algebra.DividedPowers.Cleared (projected_log_leading_at)

theorem projected_log_leading (p h D I R S U V d a E : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hh : Γ ⊢[PRAAx] le one h)
    (packet : Γ ⊢[PRAAx] parameterPacket (pw p h) p D I R S U V)
    (hd : Γ ⊢[PRAAx] le one d) (he : Γ ⊢[PRAAx] jetVanish (pw p h) D (succ d) E two)
    (gap : Γ ⊢[PRAAx] lt (pred p) I) (live : Γ ⊢[PRAAx] lt (pred p) (succ d)) :
    let q := pw p h
    let χ := projectedChi q p D I R S d a E
    let ω := omegaDigits p D I d (projectedOmega q D I R S d a E)
    let C := logOuter p h D R S U zero zero (entry χ (pred p)) (entry ω zero)
    Γ ⊢[PRAAx] scalarVector p I one C ≐
      scalarVector p I (pred p) (entry (projectedX q D R S d a E) (pred p)) := by
  unfold parameterPacket at packet
  ipra_rcases packet as ⟨_,_,_,hI,hID,hD2,hR,_,_,_⟩
  exact projected_log_leading_at p h D I I R S U d a E hp hh
    (le_trans Common.one_le_two hD2) hR hI hID hd he gap live

theorem project_log_outer_leading (p h D I R S U V d a E Y W : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hh : Γ ⊢[PRAAx] le one h)
    (packet : Γ ⊢[PRAAx] parameterPacket (pw p h) p D I R S U V)
    (hd : Γ ⊢[PRAAx] le one d) (he : Γ ⊢[PRAAx] jetVanish (pw p h) D (succ d) E two)
    (gap : Γ ⊢[PRAAx] lt (pred p) I) (live : Γ ⊢[PRAAx] lt (pred p) (succ d))
    (par : Γ ⊢[PRAAx] parameterEquation (pw p h) D I R S d Y W (pw p two)) :
    let q := pw p h
    let χ := projectedChi q p D I R S d a E
    let ω := omegaDigits p D I d (projectedOmega q D I R S d a E)
    let C := scalarVector p I (pred p) (entry (projectedX q D R S d a E) (pred p))
    Γ ⊢[PRAAx] projectJet p I (succ d) (logOuterSum p h D R S (succ d) d U Y χ ω) ≐
      CurveBranch.inert.rawSeries p I d C (unit (monicPacket p I zero zero)) := by
  refine (project_log_outer_raw _ _ _ _ _ _ _ _ _ _ _ _ _ hp packet par).eqTrans ?_
  exact jet_act_congr _ _ _ _ _ (projected_log_leading _ _ _ _ _ _ _ _ _ _ _
    hp hh packet hd he gap live) (.eqRefl _)

#print axioms projected_log_leading
#print axioms project_log_outer_leading

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
