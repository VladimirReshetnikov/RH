import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaWeightShift
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaRatio
import IPRADerivations.Combinatorics.FactorialValuationBound

/-! # Every positive cleared derivative weight has a factor p

At index j the denominator costs j + v_p(j!). The strict
factorial bound leaves a positive exponent in the shift to 2j.
Take the residue after the shift, without dividing a residue by p. -/

set_option autoImplicit false
set_option maxHeartbeats 1550000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Analysis
open Primes (prime)
open GaussianRationalSyntheticBounds (natCode_congr)
open TerminalJetExponential (factorialCost subst_factorialCost)
open LeanProofs.IPRA.Combinatorics.FactorialValuationBound (factorial_valuation_lt)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def weightQuotient (p k j : PTm n) :=
  pw p (pred (monus (j+j) (factorialCost p j))) * weight p k (factorialCost p j) j
ipra_subst weightQuotient [pw,subst_factorialCost,subst_weight]

theorem weight_factor (p k j : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hj : Γ ⊢[PRAAx] le one j) :
    Γ ⊢[PRAAx] rem (weight p k (j+j) j) (pw p k) ≐ rem (p * weightQuotient p k j) (pw p k) := by
  let c := factorialCost p j
  have low : Γ ⊢[PRAAx] lt c (j+j) :=
    le_congr (by unfold c factorialCost; ipra_ring) (.eqRefl _)
      (Common.add_le_add (le_refl j) (factorial_valuation_lt p j hp hj))
  have big := scalar_residue p k _ hp (exp_ratio_integral p (j+j) j hp (le_refl _))
  have small := scalar_residue p k _ hp (correction_integral p j hp)
  have scaled := VectorJet.multiply_natural (pw p (monus (j+j) c)) hp small
  have right := agree_congr (exp_ratio_shift p (j+j) c j hp (le_of_lt low)) (natCode_congr (mul_comm _ _)) scaled
  refine (SourceEvaluation.residues hp
    (q_agree_embed hp (agree_chain hp (VectorJet.reverse_agreement hp big) right))).eqTrans ?_
  have pos := Common.pos_of_one_le (Common.one_le_monus_of_lt _ _ low)
  have split := (congrAp2 powF pos (.eqRefl p)).eqTrans (pw_succ _ _)
  refine congrAp2 remF ((congrMul split (.eqRefl _)).eqTrans ?_) (.eqRefl _)
  unfold weightQuotient weight c
  ipra_ring

#print axioms weight_factor

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
