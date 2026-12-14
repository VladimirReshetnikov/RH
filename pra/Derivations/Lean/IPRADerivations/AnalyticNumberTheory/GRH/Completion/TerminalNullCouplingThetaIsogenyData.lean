import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaIsogenyParameter
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaFunctionalData

/-! # The functional rows with a computed parameter

Use the same isogeny lemma at both residue degrees. The only
remaining source equation is the equation for the slope. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Algebra
open Primes (prime)
open Fermat (subst_prime)
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr sequence_congr_bounded sequence_eq_of_entries)
open HeckeColengthResidueSums (scalarVector subst_scalarVector)
open HeckeColengthResidueScalar (scalar_vector_multiply)
open TerminalRowMultiplicity (digitRows subst_digitRows)
open HeckeColengthResidueAdd (sumVector subst_sumVector)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def isogenyData (s : CurveBranch) (p d D I R S P K a h C A E T : PTm n) :=
  let q := pw p (d+d)
  let Y := dividedParameter q p D d A
  isogenyFactor q p D I R S P K ⋏ isogenyEquation q p D R S d P A E ⋏
    projectJet p I (succ d) E ≐ jetMonomial p I (succ d) (pw p s.step) (unit (monicPacket p I zero zero)) ⋏
    functionalRows s q p D R S P (slopeData p (d+d) D R S d a h) d
      (functionalSource s q p D I R S d C Y T)

theorem functional_data_of_isogeny (s : CurveBranch) (p d D I R S U V P K a h C A E T : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hd : Γ ⊢[PRAAx] le one d)
    (packet : Γ ⊢[PRAAx] parameterPacket (pw p (d+d)) p D I R S U V)
    (data : Γ ⊢[PRAAx] isogenyData s p d D I R S P K a h C A E T) :
    let q := pw p (d+d)
    let Y := dividedParameter q p D d A
    Γ ⊢[PRAAx] functionalData s p d D I R S P a h C Y (isogenyError q p D I R S V d Y (pw p s.step)) T := by
  have pos : Γ ⊢[PRAAx] le one s.step := by
    cases s
    · exact Common.one_le_two
    · exact le_refl _
  have hm := le_trans (Common.succ_le_succ pos) (Valuation.lt_pw hp.andE₁ s.step)
  have eq := isogeny_parameter _ _ _ _ _ _ _ _ _ _ _ _ _ hp hd packet data.andE₁
    data.andE₂.andE₁ hm data.andE₂.andE₂.andE₁
  refine .andI ?_ (.andI eq data.andE₂.andE₂.andE₂)
  cases s
  · exact hp.andE₁
  · exact data.andE₁.andE₁

#print axioms functional_data_of_isogeny

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
