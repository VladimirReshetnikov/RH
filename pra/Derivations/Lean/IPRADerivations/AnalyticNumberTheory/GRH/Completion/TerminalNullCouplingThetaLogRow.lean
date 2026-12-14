import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaSlopeSmall
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaFunctionalHigh
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Factorization.PrimePowerConsecutive

/-! # A logarithmic coefficient from the second derivative

The multiplier p(j−1) clears the derivative of the primitive at
degree j−1. Keep it on both sides and recover the first-order
slope result without constructing a primitive at higher precision. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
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
open LeanProofs.IPRA.DiophantineNumberTheory.LinearCongruence
open LeanProofs.IPRA.Foundations.ChineseRemainder (gcd_pos)
open HeckeColengthResidueSums (scalarVector subst_scalarVector scalar_vector_at)
open HeckeColengthResidueScalar (scalar_vector_multiply)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def logRow (q p D R S y j A : PTm n) :=
  let t := p * pred j
  let C := generatorPower q D R S (p+one)
  let B := slopeTarget q p D R S (CurveBranch.inert.period p) y j
  scalarVector q D t (scalarVector q D (inst2 derivativeWeight j p) (monicMul q D R S C A)) ≐
    scalarVector q D t B
ipra_subst logRow [subst_scalarVector,subst_inst2,subst_monicMul,subst_generatorPower,
  subst_slopeTarget,CurveBranch.subst_period]

theorem log_row_result (p d D I R S U V y j A E : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (wide : Γ ⊢[PRAAx] le (p+one) D)
    (packet : Γ ⊢[PRAAx] parameterPacket (pw p (d+d)) p D I R S U V)
    (h₃ : Γ ⊢[PRAAx] le (succ two) p) (hj : Γ ⊢[PRAAx] le two j)
    (hd : Γ ⊢[PRAAx] le j d)
    (row : Γ ⊢[PRAAx] logRow (pw p (d+d)) p D R S y j A)
    (read : Γ ⊢[PRAAx] scalarVector p I one A ≐ E) :
    let q := pw p (d+d)
    Γ ⊢[PRAAx] slopeResult q p D I R S V j
      (slopeTarget q p D R S (CurveBranch.inert.period p) y j) E := by
  have red := slope_target_reduced (pw p (d+d)) p D R S (CurveBranch.inert.period p) y j
    (le_trans Common.one_le_two packet.andE₂.andE₁)
  have pos : Γ ⊢[PRAAx] le one (pred j) := by
    have e := Common.pos_of_one_le (le_trans Common.one_le_two hj)
    ipra_le! with [hj,e]
  refine slope_result_small p d D I R S U V j _ E A (p*pred j) hp wide packet hj hd red
    (Common.one_le_mul _ _ (le_trans Common.one_le_two hp.andE₁) pos) ?_ row read
  exact lt_congr (congrMul (derivative_weight_mul p j hj).eqSymm (.eqRefl _)) (.eqRefl _)
    (PrimePowerCancellation.consecutive_scaled_lt p d j h₃ hj hd)

#print axioms log_row_result

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
