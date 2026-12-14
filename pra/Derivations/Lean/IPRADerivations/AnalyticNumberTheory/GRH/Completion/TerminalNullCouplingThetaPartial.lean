import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaRow
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaSeparate

/-! The invariant for multiplying a partial binomial row by the sum of its two inputs. -/

set_option autoImplicit false
set_option maxHeartbeats 1880000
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

private theorem rotate (q F a b c d : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    let add := sumVector q F
    Γ ⊢[PRAAx] add (add a b) (add c d) ≐ add (add a (add b d)) c := by
  refine (sum_congr _ _ (.eqRefl _) (add_comm_vec q F c d)).eqTrans ?_
  exact (add_assoc_vec _ _ _ _ _ hq).eqSymm.eqTrans
    (sum_congr _ _ (add_assoc_vec _ _ _ _ _ hq) (.eqRefl _))

/-- At a partial row the next multiplication leaves exactly one
unpaired term, the contribution of A from the last cell. -/
theorem partial_row (q F R S A B m i : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hi : Γ ⊢[PRAAx] le i m) :
    Γ ⊢[PRAAx] monicMul q F R S (row q F R S A B m (succ i)) (sumVector q F A B) ≐
      sumVector q F (row q F R S A B (succ m) (succ i))
        (monicMul q F R S (cell q F R S A B m i) A) := by
  ipra_induct_upto i using [subst_monicMul,subst_sumVector,subst_row,subst_cell]
  · have pos := le_trans Common.one_le_two hq
    refine (mul_pair_congr q F R S (row_one _ _ _ _ _ _ _ pos) (.eqRefl _)).eqTrans ?_
    refine (mul_add_vec q F R S _ _ _ pos).eqTrans ((add_comm_vec _ _ _ _).eqTrans ?_)
    exact sum_congr _ _ ((pascal_first q F R S A B m hq hF hR).eqSymm.eqTrans
      (row_one _ _ _ _ _ _ _ pos).eqSymm) (.eqRefl _)
  · ipra_step [ih,hj] with [hq,hF,hR,hi] using [subst_monicMul,subst_sumVector,subst_row,subst_cell]
    ipra_scope j sh Δ shifting [q,F,R,S,A,B,m]
    have pos := le_trans Common.one_le_two hq
    have e := pascal q' F' R' S' A' B' m' j hq hF hR (lt_of_lt_of_le hj hi)
    refine (mul_pair_congr q' F' R' S' (row_succ _ _ _ _ _ _ _ _) (.eqRefl _)).eqTrans ?_
    refine (add_mul_vec q' F' R' S' _ _ _ pos).eqTrans ?_
    refine (sum_congr _ _ ih (mul_add_vec q' F' R' S' _ _ _ pos)).eqTrans ?_
    refine (rotate _ _ _ _ _ _ pos).eqTrans ?_
    exact sum_congr _ _ ((sum_congr _ _ (.eqRefl _) e.eqSymm).eqTrans
      (row_succ _ _ _ _ _ _ _ _).eqSymm) (.eqRefl _)

#print axioms partial_row

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
