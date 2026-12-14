import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaPartial

/-! The binomial theorem for arbitrary vectors of the finite monic algebra. -/

set_option autoImplicit false
set_option maxHeartbeats 1250000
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
open HeckeColengthResidueAdd (sumVector subst_sumVector sum_congr)
open HeckeColengthResidueVectorSumFold (residueVectorSumFold subst_residueVectorSumFold
  residue_vector_sum_fold_zero residue_vector_sum_fold_succ)
open TerminalRowMultiplicity (digitRows subst_digitRows)
open LeanProofs.IPRA.Combinatorics.BinomialIdentities (binom_zero' binom_self')

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem next_row (q F R S A B m : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F)) :
    Γ ⊢[PRAAx] monicMul q F R S (row q F R S A B m (succ m)) (sumVector q F A B) ≐
      row q F R S A B (succ m) (succ (succ m)) := by
  refine (partial_row q F R S A B m m hq hF hR (le_refl _)).eqTrans ?_
  exact (sum_congr _ _ (.eqRefl _) (pascal_last q F R S A B m hq hF hR).eqSymm).eqTrans
    (row_succ _ _ _ _ _ _ _ _).eqSymm

theorem binomial (q F R S A B m : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F)) :
    Γ ⊢[PRAAx] monicPower q F R S (sumVector q F A B) m ≐ row q F R S A B m (succ m) := by
  ipra_induct m using [subst_monicPower,subst_sumVector,subst_row]
  · refine (monic_power_zero _ _ _ _ _).eqTrans (Prf.eqSymm ?_)
    refine (row_one _ _ _ _ _ _ _ (le_trans Common.one_le_two hq)).eqTrans ?_
    unfold cell
    ipra_rw [binom_zero',monus_zero] using [subst_scalarVector,subst_powerPair]
    exact pair_initial _ _ _ _ _ _ hq hF hR
  · ipra_step [ih] with [hq,hF,hR] using [subst_monicPower,subst_sumVector,subst_row]
    refine (monic_power_succ _ _ _ _ _ _).eqTrans ?_
    exact (mul_pair_congr _ _ _ _ ih (.eqRefl _)).eqTrans (next_row _ _ _ _ _ _ _ hq hF hR)

#print axioms next_row
#print axioms binomial

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
