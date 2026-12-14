import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaBinRatio
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaBinResidue

/-! Preserve the common clearing power when passing from one exponential to a pair. -/

set_option autoImplicit false
set_option maxHeartbeats 1110000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Analysis
open Primes (prime)
open Fermat (subst_prime)
open TerminalJetExponential (divisor subst_divisor factorialCost subst_factorialCost
  scales rootExponent subst_rootExponent)
open HeckeColengthResidueAlgebra (packed_vectors_eq_of_entries)
open HeckeColengthResidueSums (scalarVector subst_scalarVector scalar_vector_at)
open HeckeColengthResidueScalar (scalar_vector_multiply)
open HeckeColengthMonicResidueRepack (monic_raw_residue_tensor_assoc)
open HeckeColengthResidueAlgebra (product_congr)
open LeanProofs.IPRA.Combinatorics.Binomial (binom bden)
open LeanProofs.IPRA.Analysis.Products (fact)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Keep d and k independent. The factor for the residual power
only needs the exact valuation of its own denominator. -/
def weight (p k d m : PTm n) := scalarResidue p k (expRatio p d m)
ipra_subst weight [subst_scalarResidue,subst_expRatio]

theorem bin_weight (p k d i j : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] le ((i+j)+(i+j)) d) :
    let v := factorialCost p j
    Γ ⊢[PRAAx] rem (weight p k d (i+j) * (binom (i+j) i * pw p v)) (pw p k) ≐
      rem (weight p k d i * weight p k v j) (pw p k) :=
  bin_residue _ _ _ _ _ _ hp (exp_ratio_integral p d (i+j) hp h)
    (exp_ratio_integral p d i hp (le_trans (add_le_add₂ (le_add_right _ _) (le_add_right _ _)) h))
    (correction_integral p j hp) (bin_ratio _ _ _ _ _ hp)

theorem scalar_mul_pair (q F R S a b A B : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hF : Γ ⊢[PRAAx] le one F) :
    Γ ⊢[PRAAx] monicMul q F R S (scalarVector q F a A) (scalarVector q F b B) ≐
      scalarVector q F a (scalarVector q F b (monicMul q F R S A B)) := by
  ipra_rw [monic_scalar_left _ _ _ _ _ _ _ hq] using [subst_scalarVector]
  ipra_rw [monic_scalar_right _ _ _ _ _ _ _ hq hF] using [subst_scalarVector]

#print axioms bin_weight
#print axioms scalar_mul_pair

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
