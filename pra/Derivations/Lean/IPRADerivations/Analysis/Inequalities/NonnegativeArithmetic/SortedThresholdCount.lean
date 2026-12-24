import IPRADerivations.Analysis.Inequalities.NonnegativeArithmetic.SortedPositions
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.Reindexing.RationalThresholdRows
import IPRADerivations.Core.SumTactics

/-! # Counting below a threshold on a sorted prefix

If the last size of the prefix exceeds v, no later entry can
contribute to the count at v. The row weights are arbitrary. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.BinaryDamping

open_ipra
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open LeanProofs.IPRA.Foundations.GeneratedModels.TermHull (bounded_iff)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open ReciprocalThreshold (count count_sum hits hit_at)

theorem sorted.count_prefix {M : PRAModel} {x : M.V} {k K v : PTm 1} {u : PTm 2}
    (h : sorted M x u K) (a : PTm 2) (cut : lt k K ∈ theory M x)
    (small : lt v (inst2 u k (var 0)) ∈ theory M x) :
    (count a u (succ k) (var 0) v ≐ count a u K (var 0) v) ∈ theory M x := by
  let f := rowB (hits a u)
  let y := pairT v (var 0 : PTm 1)
  have tail : Fm.all (lt (var 0) (Syn.shift (monus K (succ k))) ⟶
      inst2 f (Syn.shift (succ k) + var 0) (Syn.shift y) ≐ zero) ∈ theory M x := by
    refine (bounded_iff M x _ ?_ _).mpr ?_
    · exact trivial
    intro i hi
    simp only [Fm.subst_eq,subst_inst2,PTm.subst_add,PTm.subst_zero,Syn.subst_inst_shift,
      Syn.subst_var,Syn.inst_zero]
    have fit : lt (succ k+i) K ∈ theory M x := by
      ipra_derive [hi,cut]
      exact le_congr (add_succ (succ k) i) (eq_add_of_le cut).eqSymm (add_le_add_left _ hi)
    have late : le k (succ k+i) ∈ theory M x := by
      ipra_derive []
      exact le_trans (le_succ_self _) (le_add_right _ _)
    ipra_derive [small,up := h.mono late fit]
    refine (hit_at a u v (succ k+i) (var 0)).eqTrans
      ((congrMul (.eqRefl _) (eqb_of_ne ?_)).eqTrans (mul_zero _))
    exact .impI (le_lt_absurd _ Prf.hyp0 (lt_of_lt_of_le small up).wk)
  ipra_derive [cut,tail]
  exact (count_sum a u _ _ _).eqTrans
    ((LeanProofs.IPRA.SumTactics.sum_cut_at_bounded f cut tail).eqSymm.eqTrans (count_sum a u _ _ _).eqSymm)

#print axioms sorted.count_prefix

end LeanProofs.IPRA.Analysis.BinaryDamping
