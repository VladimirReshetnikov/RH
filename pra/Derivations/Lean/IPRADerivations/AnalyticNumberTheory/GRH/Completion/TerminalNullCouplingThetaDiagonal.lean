import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaPrefixProduct

/-! Compute the increment of a triangular sum by separating its last diagonal. -/

set_option autoImplicit false
set_option maxHeartbeats 1590000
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

private theorem inner (f g : PTm 2) (q F R S x y m i : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hi : Γ ⊢[PRAAx] lt i (succ m)) :
    let v := prefixData q F y
    let u := crossBody f (prefixBody g)
    Γ ⊢[PRAAx] inst2 u i (crossData q F R S x v (succ m)) ≐
      sumVector q F (inst2 u i (crossData q F R S x v m))
        (inst2 (crossBody f g) i (crossData q F R S x y (succ m))) := by
  intro v u
  refine (cross_at f (prefixBody g) q F R S x v _ i).eqTrans ?_
  refine (mul_pair_congr q F R S (.eqRefl _) (prefix_inner g q F y _ _ hi)).eqTrans ?_
  exact (mul_add_vec _ _ _ _ _ _ _ hq).eqTrans (sum_congr _ _
    (cross_at f (prefixBody g) q F R S x v _ i).eqSymm (cross_at f g q F R S x y _ i).eqSymm)

/-- Increasing the bound on i+j adds exactly the next diagonal. -/
theorem triangle_succ (f g : PTm 2) (q F R S x y m : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    let v := prefixData q F y
    Γ ⊢[PRAAx] cauchy f (prefixBody g) q F R S x v (succ m) ≐
      sumVector q F (cauchy f (prefixBody g) q F R S x v m) (cauchy f g q F R S x y (succ m)) := by
  intro v
  let u := crossBody f (prefixBody g)
  let a := crossData q F R S x v m
  let b := crossData q F R S x y (succ m)
  let c := crossData q F R S x v (succ m)
  have inside : Γ ⊢[PRAAx] residueVectorSumFold u q F (succ m) c ≐
      sumVector q F (residueVectorSumFold u q F (succ m) a)
        (residueVectorSumFold (crossBody f g) q F (succ m) b) := by
    unfold a b c v u
    refine fold_add _ _ _ _ _ _ _ _ _ hq ?_
    ipra_enter [hi] with [hq] using [subst_crossData,subst_prefixData]
    exact inner _ _ _ _ _ _ _ _ _ _ hq hi
  refine (residue_vector_sum_fold_succ u q F (succ m) c).eqTrans ?_
  refine (sum_congr _ _ inside (cross_boundary f g q F R S x y (succ m) hq)).eqTrans ?_
  exact (add_assoc_vec _ _ _ _ _ hq).eqTrans
    (sum_congr _ _ (.eqRefl _) (residue_vector_sum_fold_succ _ _ _ _ _).eqSymm)

#print axioms triangle_succ

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
