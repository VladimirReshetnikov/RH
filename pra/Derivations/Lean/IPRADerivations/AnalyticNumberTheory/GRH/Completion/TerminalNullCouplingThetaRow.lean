import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaPascal
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaAdd

/-! Compute a partial row of the binomial expansion in the monic quotient. -/

set_option autoImplicit false
set_option maxHeartbeats 1310000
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

def rowData (q F R S A B m : PTm n) :=
  pairT (pairT (pairT q F) (pairT R S)) (pairT (pairT A B) m)
ipra_subst rowData

def rowBody : PTm 2 :=
  let a := fstT (fstT (var 1))
  let b := sndT (fstT (var 1))
  let c := fstT (sndT (var 1))
  cell (fstT a) (sndT a) (fstT b) (sndT b) (fstT c) (sndT c) (sndT (sndT (var 1))) (var 0)

theorem row_body_at (q F R S A B m i : PTm n) :
    Γ ⊢[PRAAx] inst2 rowBody i (rowData q F R S A B m) ≐ cell q F R S A B m i := by
  ipra_eval [rowBody,rowData,subst_cell]

/-- Sum the first N entries of the m-th row. -/
def row (q F R S A B m N : PTm n) :=
  residueVectorSumFold rowBody q F N (rowData q F R S A B m)
ipra_subst row [subst_residueVectorSumFold,subst_rowData]

theorem row_succ (q F R S A B m N : PTm n) :
    Γ ⊢[PRAAx] row q F R S A B m (succ N) ≐
      sumVector q F (row q F R S A B m N) (cell q F R S A B m N) :=
  (residue_vector_sum_fold_succ _ _ _ _ _).eqTrans
    (sum_congr _ _ (.eqRefl _) (row_body_at _ _ _ _ _ _ _ _))

theorem row_one (q F R S A B m : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] row q F R S A B m one ≐ cell q F R S A B m zero :=
  (row_succ q F R S A B m zero).eqTrans
    ((sum_congr _ _ (residue_vector_sum_fold_zero _ _ _ _) (.eqRefl _)).eqTrans
      (zero_scalar _ _ _ _ hq))

#print axioms row_body_at
#print axioms row_succ
#print axioms row_one

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
