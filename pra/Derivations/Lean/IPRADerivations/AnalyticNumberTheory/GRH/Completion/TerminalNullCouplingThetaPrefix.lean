import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaFoldAdd

/-! Inclusive prefixes of a vector sum and replacement of its summands on the live interval. -/

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open HeckeColengthResidueAdd (sum_congr)
open HeckeColengthResidueVectorSumFold (residueVectorSumFold subst_residueVectorSumFold
  residue_vector_sum_fold_zero residue_vector_sum_fold_succ)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def prefixData (q F x : PTm n) := pairT q (pairT F x)
ipra_subst prefixData

def prefixBody (g : PTm 2) : PTm 2 :=
  let y := sndT (var 1)
  residueVectorSumFold g (fstT (var 1)) (fstT y) (succ (var 0)) (sndT y)

theorem prefix_at (g : PTm 2) (q F x i : PTm n) :
    Γ ⊢[PRAAx] inst2 (prefixBody g) i (prefixData q F x) ≐ residueVectorSumFold g q F (succ i) x := by
  ipra_eval [prefixBody,prefixData,subst_residueVectorSumFold]

theorem fold_congr (f g : PTm 2) (q F N x y : PTm n)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      inst2 f (var 0) (Syn.shift x) ≐ inst2 g (var 0) (Syn.shift y))) :
    Γ ⊢[PRAAx] residueVectorSumFold f q F N x ≐ residueVectorSumFold g q F N y := by
  ipra_induct_upto N using [subst_residueVectorSumFold]
  · exact (residue_vector_sum_fold_zero _ _ _ _).eqTrans (residue_vector_sum_fold_zero _ _ _ _).eqSymm
  · ipra_step [ih,hi] using [subst_residueVectorSumFold]
    ipra_rw [residue_vector_sum_fold_succ f,residue_vector_sum_fold_succ g]
    exact sum_congr _ _ ih (h.allOpen.wk2.impE hi)

#print axioms subst_prefixData
#print axioms prefix_at
#print axioms fold_congr

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
