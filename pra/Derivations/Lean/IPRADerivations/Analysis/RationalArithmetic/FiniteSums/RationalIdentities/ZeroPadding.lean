import IPRADerivations.Core.RewriteTactics
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.ZeroTerms
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.RationalSumSegments
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.Reindexing.RationalKernel
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Totient.Totatives

/-! # Extending a rational sum by zero terms -/

set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace LeanProofs.IPRA.Analysis.RationalSumPadding

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Totatives (sg_lt sg_le)
open RationalGaussianEmbedding (scalarZero subst_scalarZero)
open RationalArithmetic (select subst_select select_zero select_one)
open RationalFiniteSum (sum_well_formed subst_sum)
open RationalSumZero (add_zero_right)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def keepPath (w M z : PTm n) := select (Signum.sg (monus M w)) scalarZero z
ipra_subst keepPath [Signum.sg]

def paddedBody (f : PTm 2) : PTm 2 :=
  keepPath (var 0) (fstT (var 1)) (inst2 f (var 0) (sndT (var 1)))

theorem padded_body_at (f : PTm 2) (w M x : PTm n) :
    Γ ⊢[PRAAx] inst2 (paddedBody f) w (pairT M x) ≐ keepPath w M (inst2 f w x) := by
  unfold paddedBody
  rw [inst2]
  simp only [subst_keepPath,subst_inst2,subst_fstT,subst_sndT,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_rw [fst_pair,snd_pair] using [subst_keepPath,subst_inst2]

theorem padded_body_tail (f : PTm 2) (M x t : PTm n) :
    Γ ⊢[PRAAx] RationalFiniteSum.sum (paddedBody f) (M+t) (pairT M x) ≐
      RationalFiniteSum.sum f M x := by
  ipra_induct_upto t using [subst_sum,subst_pairT]
  · refine (RationalSumSegments.sum_congr _ (add_zero _) (.eqRefl _)).eqTrans ?_
    refine RationalKernel.sum_eq _ _ _ _ _ ?_
    ipra_enter [hi] using [subst_pairT]
    exact (padded_body_at _ _ _ _).eqTrans (select_one _ _ _ (sg_lt hi))
  · ipra_step [ih,_hi] using [subst_sum,subst_pairT]
    refine (RationalSumSegments.sum_congr _ (add_succ _ _) (.eqRefl _)).eqTrans ?_
    refine (RationalFiniteSum.sum_succ _ _ _).eqTrans ?_
    refine (RationalAlgebra.add_congr ih ?_).eqTrans (add_zero_right _ (sum_well_formed _ _ _))
    exact (padded_body_at _ _ _ _).eqTrans (select_zero _ _ _ (sg_le (le_add_right _ _)))

theorem padded_body_sum (f : PTm 2) (M W x : PTm n) (h : Γ ⊢[PRAAx] le M W) :
    Γ ⊢[PRAAx] RationalFiniteSum.sum (paddedBody f) W (pairT M x) ≐ RationalFiniteSum.sum f M x :=
  (RationalSumSegments.sum_congr _ (eq_add_of_le h) (.eqRefl _)).eqTrans (padded_body_tail _ _ _ _)

#print axioms padded_body_at
#print axioms padded_body_tail
#print axioms padded_body_sum

end LeanProofs.IPRA.Analysis.RationalSumPadding
