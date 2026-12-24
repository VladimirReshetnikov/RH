import IPRADerivations.Core.MultiSums
import IPRADerivations.Core.SumOrder
import IPRADerivations.Core.SumTactics
import IPRADerivations.Foundations.NaturalHistogram
import IPRADerivations.Foundations.GeneratedModels.Membership
import IPRADerivations.Foundations.GeneratedModels.TermInduction

/-! # Multiplicities in a translated prefix of a bounded family -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Foundations.NaturalHistogram

open_ipra
open GeneratedModels (theory mem_or_iff)
open GeneratedModels.TermHull (bounded_iff)
open ModelCompleteness (PRAModel)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem count_prefix (U : PTm 2) (y t : PTm n) {N J : PTm n} (hn : Γ ⊢[PRAAx] le N J) :
    Γ ⊢[PRAAx] le (count U N y t) (count U J y t) :=
  le_congr (count_sum U N y t).eqSymm (count_sum U J y t).eqSymm
    (le_of_eq_add (SumTactics.sum_split_of_le _ hn))

private theorem succ_indicator_le (a t : PTm n) :
    Γ ⊢[PRAAx] le (eqb (succ a) t) (eqb a (pred t)) := by
  refine .orE (eq_or_ne (succ a) t) ?_ ?_
  · have e : ((succ a ≐ t) :: Γ) ⊢[PRAAx] a ≐ pred t :=
      (pred_succ a).eqSymm.eqTrans (congrPred Prf.hyp0)
    exact le_congr (.eqRefl _) (eqb_of_eq e).eqSymm (Common.eqb_le_one _ _)
  · exact le_congr (eqb_of_ne Prf.hyp0).eqSymm (.eqRefl _) (zero_le _)

/-- The inequality includes t = 0, where the translated family has no hits. -/
theorem count_succ_le (U : PTm 2) (J y t : PTm n) :
    Γ ⊢[PRAAx] le (count (succ U) J y t) (count U J y (pred t)) := by
  refine le_congr (count_sum _ _ _ _).eqSymm (count_sum _ _ _ _).eqSymm
    (sum_le_params _ _ _ _ _ ?_)
  ipra_enter [_hi] using [subst_pairT, PTm.subst_pred]
  exact le_congr (indicator_at _ _ _ _).eqSymm (indicator_at _ _ _ _).eqSymm
    (succ_indicator_le _ _)

theorem count_outside {U : PTm 2} {J y X t : PTm n}
    (fit : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift J) ⟶
      lt (inst2 U (var 0) (Syn.shift y)) (Syn.shift X)))
    (ht : Γ ⊢[PRAAx] le X t) : Γ ⊢[PRAAx] count U J y t ≐ zero := by
  refine (count_sum _ _ _ _).eqTrans (sum_zero_of_bounded _ _ _ ?_)
  ipra_enter [hi] with [ht] using [subst_pairT]
  exact (indicator_at _ _ _ _).eqTrans (eqb_zero_of_lt
    (lt_of_lt_of_le (fit.allOpen.wk.impE hi) ht))

variable {M : PRAModel} {x : M.V} {U : PTm 2} {N J y X d : PTm 1}

theorem count_le_all (t : PTm 1)
    (fit : ∀ i, lt i J ∈ theory M x → lt (inst2 U i y) X ∈ theory M x)
    (cap : ∀ k, lt k X ∈ theory M x → le (count U J y k) d ∈ theory M x) :
    le (count U J y t) d ∈ theory M x := by
  have cases : (lt t X ⋎ le X t) ∈ theory M x := by
    ipra_derive []
    exact lt_or_le _ _
  rcases mem_or_iff.mp cases with hi | ho
  · exact cap t hi
  · have all := (bounded_iff M x (lt (inst2 U (var 0) (Syn.shift y)) (Syn.shift X))
      trivial J).mpr (by
        simpa only [subst_lt, subst_inst2, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift]
          using fit)
    ipra_derive [all, ho]
    exact le_congr (count_outside all ho).eqSymm (.eqRefl _) (zero_le _)

theorem shifted_count_le (t : PTm 1) (hn : le N J ∈ theory M x)
    (fit : ∀ i, lt i J ∈ theory M x → lt (inst2 U i y) X ∈ theory M x)
    (cap : ∀ k, lt k X ∈ theory M x → le (count U J y k) d ∈ theory M x) :
    le (count (succ (succ U)) N y t) d ∈ theory M x := by
  ipra_derive [hn, h := count_le_all (pred (pred t)) fit cap]
  exact le_trans (count_prefix _ _ _ hn) (le_trans (count_succ_le _ _ _ _)
    (le_trans (count_succ_le _ _ _ _) h))

#print axioms count_prefix
#print axioms count_succ_le
#print axioms count_outside
#print axioms count_le_all
#print axioms shifted_count_le

end LeanProofs.IPRA.Foundations.NaturalHistogram
