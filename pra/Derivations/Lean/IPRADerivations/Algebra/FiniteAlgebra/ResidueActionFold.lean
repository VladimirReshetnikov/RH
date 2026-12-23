import IPRADerivations.Algebra.FiniteAlgebra.ResidueScalarIteration
import IPRADerivations.Algebra.FiniteAlgebra.ResidueVectorFubini
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.VectorScaling

/-! # Fixed actions commute with finite sums of residue vectors

A coefficient can act by a fixed number of right multiplications and
then a natural scalar. The two folds may use different data layouts. -/

set_option autoImplicit false
set_option maxHeartbeats 900000

namespace LeanProofs.IPRA.Algebra.FiniteAlgebra

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic (scalarVector subst_scalarVector)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthResidueAdd (sumVector subst_sumVector sum_congr)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthResidueVectorSumFold
  (residueVectorSumFold subst_residueVectorSumFold residue_vector_sum_fold_zero residue_vector_sum_fold_succ)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRowMultiplicity (digitRows)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem vector_fold_congr (f g : PTm 2) (M D N x y : PTm n)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      inst2 f (var 0) (Syn.shift x) ≐ inst2 g (var 0) (Syn.shift y))) :
    Γ ⊢[PRAAx] residueVectorSumFold f M D N x ≐ residueVectorSumFold g M D N y := by
  ipra_induct_upto N using [subst_residueVectorSumFold]
  · exact (residue_vector_sum_fold_zero _ _ _ _).eqTrans (residue_vector_sum_fold_zero _ _ _ _).eqSymm
  ipra_step [ih,hi] using [subst_residueVectorSumFold]
  ipra_rw [residue_vector_sum_fold_succ f,residue_vector_sum_fold_succ g]
  exact sum_congr _ _ ih (h.allOpen.wk2.impE hi)

def iterateScale (M P D c t a V : PTm n) :=
  scalarVector M D a (residueIter M P D c t V)

ipra_subst iterateScale [subst_scalarVector,subst_residueIter]

theorem iterateScale_empty (M P D c t a : PTm n) :
    Γ ⊢[PRAAx] iterateScale M P D c t a (digitRows M D zero) ≐ digitRows M D zero := by
  unfold iterateScale
  ipra_rw [residue_iter_empty] using [subst_scalarVector]
  exact scalar_zero_vec _ _ _

theorem iterateScale_sum (M P D c t a U V : PTm n) (hM : Γ ⊢[PRAAx] le one M) :
    Γ ⊢[PRAAx] iterateScale M P D c t a (sumVector M D U V) ≐
      sumVector M D (iterateScale M P D c t a U) (iterateScale M P D c t a V) := by
  unfold iterateScale
  ipra_rw [residue_iter_sum _ _ _ _ _ _ _ hM] using [subst_scalarVector]
  exact scalar_sum_vec _ _ _ _ _ hM

theorem iterateScale_fold (f g : PTm 2) (M P D c t a N x y : PTm n) (hM : Γ ⊢[PRAAx] le one M)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      inst2 f (var 0) (Syn.shift x) ≐
      iterateScale (Syn.shift M) (Syn.shift P) (Syn.shift D) (Syn.shift c) (Syn.shift t)
        (Syn.shift a) (inst2 g (var 0) (Syn.shift y)))) :
    Γ ⊢[PRAAx] residueVectorSumFold f M D N x ≐
      iterateScale M P D c t a (residueVectorSumFold g M D N y) := by
  ipra_induct_upto N using [subst_residueVectorSumFold,subst_iterateScale]
  · ipra_rw [residue_vector_sum_fold_zero f,residue_vector_sum_fold_zero g,iterateScale_empty]
      using [subst_iterateScale]
  ipra_step [ih,hi] with [hM] using [subst_residueVectorSumFold,subst_iterateScale]
  ipra_rw [residue_vector_sum_fold_succ f,residue_vector_sum_fold_succ g]
    using [subst_iterateScale]
  exact (sum_congr _ _ ih (h.allOpen.wk2.impE hi)).eqTrans (iterateScale_sum _ _ _ _ _ _ _ _ hM).eqSymm

theorem scalar_fold (f g : PTm 2) (M D a N x y : PTm n) (hM : Γ ⊢[PRAAx] le one M)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶ inst2 f (var 0) (Syn.shift x) ≐
      scalarVector (Syn.shift M) (Syn.shift D) (Syn.shift a) (inst2 g (var 0) (Syn.shift y)))) :
    Γ ⊢[PRAAx] residueVectorSumFold f M D N x ≐ scalarVector M D a (residueVectorSumFold g M D N y) := by
  refine (iterateScale_fold f g M zero D zero zero a N x y hM ?_).eqTrans ?_
  · ipra_enter [hi]
    unfold iterateScale
    ipra_rw [residue_iter_zero] using [subst_scalarVector]
    exact h.allOpen.wk.impE hi
  · unfold iterateScale
    ipra_rw [residue_iter_zero] using [subst_scalarVector]

#print axioms scalar_fold
#print axioms vector_fold_congr
#print axioms iterateScale_empty
#print axioms iterateScale_sum
#print axioms iterateScale_fold

end LeanProofs.IPRA.Algebra.FiniteAlgebra
