import IPRADerivations.Algebra.FiniteAlgebra.ResidueScalarLaws
import IPRADerivations.Algebra.FiniteAlgebra.ResidueVectorSumFold
import IPRADerivations.Core.Fubini
import IPRADerivations.Core.EvalTactics

/-! # Exchanging two finite sums of residue vectors

The four-term exchange uses only associativity and commutativity of the
packed sum. Starting every fold at the packed zero also handles either
empty side and arbitrary representatives of the individual entries. -/

set_option autoImplicit false
set_option maxHeartbeats 820000

namespace LeanProofs.IPRA.Algebra.FiniteAlgebra

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthResidueAdd
  (sumVector subst_sumVector sum_congr)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthResidueVectorSumFold
  (residueVectorSumFold subst_residueVectorSumFold residue_vector_sum_fold_zero residue_vector_sum_fold_succ)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRowMultiplicity (digitRows subst_digitRows)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem vector_exchange (q D A B C E : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] sumVector q D (sumVector q D A B) (sumVector q D C E) ≐
      sumVector q D (sumVector q D A C) (sumVector q D B E) := by
  refine (add_assoc_vec _ _ _ _ _ hq).eqTrans (Prf.eqTrans ?_ (add_assoc_vec _ _ _ _ _ hq).eqSymm)
  refine sum_congr _ _ (.eqRefl _) ?_
  exact (add_assoc_vec q D B C E hq).eqSymm.eqTrans
    ((sum_congr _ _ (add_comm_vec _ _ _ _) (.eqRefl _)).eqTrans (add_assoc_vec _ _ _ _ _ hq))

def gridData (q D k x : PTm n) := pairT (pairT q D) (pairT k x)

def gridBody (f : PTm 2) : PTm 2 :=
  let a := fstT (var 1)
  let b := sndT (var 1)
  residueVectorSumFold f (fstT a) (sndT a) (fstT b) (pairT (var 0) (sndT b))

def gridSum (f : PTm 2) (q D m k x : PTm n) :=
  residueVectorSumFold (gridBody f) q D m (gridData q D k x)

ipra_subst gridData
ipra_subst gridSum [subst_residueVectorSumFold,subst_gridData]

theorem gridBody_at (f : PTm 2) (q D k x i : PTm n) :
    Γ ⊢[PRAAx] inst2 (gridBody f) i (gridData q D k x) ≐ residueVectorSumFold f q D k (pairT i x) := by
  ipra_eval [gridBody,gridData,subst_residueVectorSumFold]

theorem grid_zero (f : PTm 2) (q D k x : PTm n) :
    Γ ⊢[PRAAx] gridSum f q D zero k x ≐ digitRows q D zero :=
  residue_vector_sum_fold_zero _ _ _ _

theorem grid_succ (f : PTm 2) (q D m k x : PTm n) :
    Γ ⊢[PRAAx] gridSum f q D (succ m) k x ≐
      sumVector q D (gridSum f q D m k x) (residueVectorSumFold f q D k (pairT m x)) :=
  (residue_vector_sum_fold_succ _ _ _ _ _).eqTrans (sum_congr _ _ (.eqRefl _) (gridBody_at _ _ _ _ _ _))

theorem grid_empty (f : PTm 2) (q D m x : PTm n) :
    Γ ⊢[PRAAx] gridSum f q D m zero x ≐ digitRows q D zero := by
  ipra_induct m using [subst_gridSum,subst_digitRows]
  · exact grid_zero _ _ _ _ _
  ipra_step [ih] using [subst_gridSum,subst_digitRows]
  exact (grid_succ _ _ _ _ _ _).eqTrans ((sum_congr _ _ ih (residue_vector_sum_fold_zero _ _ _ _)).eqTrans
    (empty_add_empty _ _))

theorem fold_add (f g h : PTm 2) (q D N x y z : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (e : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶ inst2 f (var 0) (Syn.shift x) ≐
      sumVector (Syn.shift q) (Syn.shift D) (inst2 g (var 0) (Syn.shift y)) (inst2 h (var 0) (Syn.shift z)))) :
    Γ ⊢[PRAAx] residueVectorSumFold f q D N x ≐
      sumVector q D (residueVectorSumFold g q D N y) (residueVectorSumFold h q D N z) := by
  ipra_induct_upto N using [subst_residueVectorSumFold,subst_sumVector]
  · ipra_rw [residue_vector_sum_fold_zero f,residue_vector_sum_fold_zero g,
      residue_vector_sum_fold_zero h,empty_add_empty] using [subst_sumVector]
  ipra_step [ih,hi] with [hq] using [subst_residueVectorSumFold,subst_sumVector]
  ipra_rw [residue_vector_sum_fold_succ f,residue_vector_sum_fold_succ g,
    residue_vector_sum_fold_succ h] using [subst_sumVector]
  exact (sum_congr _ _ ih (e.allOpen.wk2.impE hi)).eqTrans (vector_exchange _ _ _ _ _ _ hq)

theorem grid_extend (a : PTm 3) (q D m k x : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] gridSum (colB a) q D k (succ m) x ≐
      sumVector q D (gridSum (colB a) q D k m x) (residueVectorSumFold (rowB a) q D k (pairT m x)) := by
  refine fold_add (gridBody (colB a)) (gridBody (colB a)) (rowB a) q D k
    (gridData q D (succ m) x) (gridData q D m x) (pairT m x) hq ?_
  ipra_enter [_hj] using [subst_gridData,subst_sumVector]
  ipra_scope j sh Δ shifting [q,D,m,x]
  have lhs := gridBody_at (Γ := Δ) (colB a) q' D' (succ m') x' j
  have rhs := gridBody_at (Γ := Δ) (colB a) q' D' m' x' j
  exact lhs.eqTrans ((residue_vector_sum_fold_succ _ _ _ _ _).eqTrans
    (sum_congr _ _ rhs.eqSymm ((Fubini.col_pt a m' j x').eqTrans (Fubini.row_pt a m' j x').eqSymm)))

theorem vector_fubini (a : PTm 3) (q D m k x : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] gridSum (rowB a) q D m k x ≐ gridSum (colB a) q D k m x := by
  ipra_induct m using [subst_gridSum]
  · exact (grid_zero _ _ _ _ _).eqTrans (grid_empty _ _ _ _ _).eqSymm
  ipra_step [ih] with [hq] using [subst_gridSum]
  exact (grid_succ _ _ _ _ _ _).eqTrans ((sum_congr _ _ ih (.eqRefl _)).eqTrans
    (grid_extend _ _ _ _ _ _ hq).eqSymm)

#print axioms vector_exchange
#print axioms fold_add
#print axioms grid_extend
#print axioms vector_fubini

end LeanProofs.IPRA.Algebra.FiniteAlgebra
