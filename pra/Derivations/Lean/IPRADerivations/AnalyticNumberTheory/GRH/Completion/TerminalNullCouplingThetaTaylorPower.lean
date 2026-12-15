import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaTaylorWeight
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaWeightedPacket

/-! # Powers of a signed Taylor parameter in the monic algebra -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Algebra
open Primes (prime)
open Coefficients
open LeanProofs.IPRA.Analysis
open FiniteExponential (powerCode)
open RationalDeterminantPrimeIntegral (integral_normalize)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem signed_weight_power (p k F R S h j : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] le two (pw p k))
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F)) :
    let q := pw p k
    let L := actionScalar q F R S
    Γ ⊢[PRAAx] coeffScale q F (weight p k (j+j) j)
      (coeffPower q F R S (L (signedResidue p k h)) j) ≐
        L (signedWeight p k j (powerCode h j)) := by
  intro q L
  have pos := le_trans Common.one_le_two hq
  have t := scalar_residue p k _ hp (integral_normalize p one (FiniteExponential.power h j) hp
    (le_refl one) (ValuationMul.not_dvd_one hp.andE₁))
  have v := scalar_residue p k _ hp (integral_normalize p one
    (LogarithmExponentialCoefficients.value h) hp (le_refl one) (ValuationMul.not_dvd_one hp.andE₁))
  have eq := SourceEvaluation.residues hp (q_agree_embed hp
    (agree_chain hp (VectorJet.reverse_agreement hp (signed_power_agreement p k h _ j hp v)) t))
  refine (scalar_right_congr _ _ _ (coeff_power_scaled_unit q F R S _ j hq hF hR)).eqTrans ?_
  exact (scalar_right_congr _ _ _ (scalar_residue_congr q F _ _ _ pos eq)).eqTrans
    (scale_mul _ _ _ _ _ pos)

#print axioms signed_weight_power

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
