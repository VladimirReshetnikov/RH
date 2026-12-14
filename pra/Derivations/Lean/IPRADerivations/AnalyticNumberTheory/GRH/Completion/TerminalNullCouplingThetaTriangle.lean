import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaDiagonal

/-! Regroup the diagonal sums through a finite order without any assumption on the inputs beyond the product formula. -/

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

theorem cauchy_zero (f g : PTm 2) (q F R S x y : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] cauchy f g q F R S x y zero ≐ monicMul q F R S (inst2 f zero x) (inst2 g zero y) := by
  refine (residue_vector_sum_fold_succ _ _ _ _ _).eqTrans ?_
  refine (sum_congr _ _ (residue_vector_sum_fold_zero _ _ _ _) (cross_at f g q F R S x y _ _)).eqTrans ?_
  exact (zero_add_product _ _ _ _ _ _ hq).eqTrans
    (mul_pair_congr _ _ _ _ (.eqRefl _) (congrInst2 g (monus_zero _) (.eqRefl _)))

def rowsThrough (f g u : PTm 2) (q F R S x y z m : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift (succ m)) ⟶
      inst2 u (var 0) (Syn.shift z) ≐ cauchy f g (Syn.shift q) (Syn.shift F)
        (Syn.shift R) (Syn.shift S) (Syn.shift x) (Syn.shift y) (var 0))
ipra_subst rowsThrough [Syn.subst_shift,Syn.shift_subst,subst_inst2,subst_cauchy]

/-- Given the diagonal identities through m, sum over the triangle
by fixing the left index and taking the inclusive prefix on the right. -/
theorem triangle_sum (f g u : PTm 2) (q F R S x y z m : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (h : Γ ⊢[PRAAx] rowsThrough f g u q F R S x y z m) :
    Γ ⊢[PRAAx] residueVectorSumFold u q F (succ m) z ≐
      cauchy f (prefixBody g) q F R S x (prefixData q F y) m := by
  ipra_induct_upto m using [subst_residueVectorSumFold,subst_cauchy,subst_prefixData]
  · have hz : Γ ⊢[PRAAx] inst2 u zero z ≐ cauchy f g q F R S x y zero := by
      ipra_specialize h at zero as e using [rowsThrough,subst_inst2,subst_cauchy]
      exact e.impE (Common.one_le_succ _)
    refine (residue_vector_sum_fold_succ _ _ _ _ _).eqTrans ?_
    refine (sum_congr _ _ (residue_vector_sum_fold_zero _ _ _ _)
      (hz.eqTrans (cauchy_zero _ _ _ _ _ _ _ _ hq))).eqTrans ?_
    exact (zero_add_product _ _ _ _ _ _ hq).eqTrans
      (((cauchy_zero f (prefixBody g) _ _ _ _ _ _ hq).eqTrans
        (prefix_zero_product _ _ _ _ _ _ _ hq)).eqSymm)
  · ipra_step [ih,hi] with [hq,h] using [subst_residueVectorSumFold,subst_cauchy,subst_prefixData,subst_rowsThrough]
    ipra_scope i sh Δ shifting [q,F,R,S,x,y,z]
    have hs : Δ ⊢[PRAAx] inst2 u (succ i) z' ≐ cauchy f g q' F' R' S' x' y' (succ i) := by
      have next : Δ ⊢[PRAAx] lt (succ i) (succ (sh m)) := (succ_monus_succ _ _).eqTrans hi
      ipra_specialize h at (succ i) as hv using [rowsThrough,subst_inst2,subst_cauchy]
      exact hv.impE next
    exact (residue_vector_sum_fold_succ _ _ _ _ _).eqTrans ((sum_congr _ _ ih hs).eqTrans
      (triangle_succ _ _ _ _ _ _ _ _ _ hq).eqSymm)

#print axioms cauchy_zero
#print axioms triangle_sum

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
