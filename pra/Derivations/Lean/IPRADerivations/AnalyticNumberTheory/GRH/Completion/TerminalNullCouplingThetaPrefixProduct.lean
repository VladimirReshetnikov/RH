import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaPrefix
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaZeroProduct
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaCauchy
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaSeparate

/-! Separate the last term in a Cauchy product of a series with an inclusive prefix. -/

set_option autoImplicit false
set_option maxHeartbeats 1470000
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

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem prefix_zero_product (g : PTm 2) (q F R S A y : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] monicMul q F R S A (inst2 (prefixBody g) zero (prefixData q F y)) ≐
      monicMul q F R S A (inst2 g zero y) := by
  have start := (prefix_at (Γ := Γ) g q F y zero).eqTrans
    ((residue_vector_sum_fold_succ _ _ _ _ _).eqTrans
      (sum_congr _ _ (residue_vector_sum_fold_zero _ _ _ _) (.eqRefl _)))
  refine (mul_pair_congr q F R S (.eqRefl _) start).eqTrans ?_
  exact (mul_add_vec _ _ _ _ _ _ _ hq).eqTrans
    ((sum_congr _ _ (empty_product _ _ _ _ _) (.eqRefl _)).eqTrans
      (zero_add_product _ _ _ _ _ _ hq))

theorem prefix_inner (g : PTm 2) (q F y m i : PTm n) (hi : Γ ⊢[PRAAx] lt i (succ m)) :
    let v := prefixData q F y
    Γ ⊢[PRAAx] inst2 (prefixBody g) (monus (succ m) i) v ≐
      sumVector q F (inst2 (prefixBody g) (monus m i) v) (inst2 g (monus (succ m) i) y) := by
  intro v
  have e := Common.monus_succ_of_le (Common.le_of_lt_succ hi)
  refine (prefix_at g q F y _).eqTrans ((residue_vector_sum_fold_succ _ _ _ _ _).eqTrans ?_)
  refine sum_congr _ _ (Prf.eqTrans ?_ (prefix_at g q F y _).eqSymm) (.eqRefl _)
  ipra_rw [e] using [subst_residueVectorSumFold]

theorem cross_boundary (f g : PTm 2) (q F R S x y m : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    let v := prefixData q F y
    Γ ⊢[PRAAx] inst2 (crossBody f (prefixBody g)) m (crossData q F R S x v m) ≐
      inst2 (crossBody f g) m (crossData q F R S x y m) := by
  intro v
  refine (cross_at f (prefixBody g) q F R S x v m m).eqTrans
    (Prf.eqTrans ?_ (cross_at f g q F R S x y m m).eqSymm)
  ipra_rw [monus_self] using [subst_monicMul,subst_inst2]
  exact prefix_zero_product _ _ _ _ _ _ _ hq

#print axioms prefix_zero_product
#print axioms prefix_inner
#print axioms cross_boundary

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
