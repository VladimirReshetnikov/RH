import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaFilter

/-! A sum indexed by retained positions equals the sum over the original
indices with rejected terms set to zero. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Signum (sg)
open LeanProofs.IPRA.Foundations.BoundedReflection (sg_cases)
open LeanProofs.IPRA.Foundations.FilteredEnumeration (rank rank_zero rank_succ)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem rank_sum_succ (K f : PTm 2) (i y x : PTm n) :
    Γ ⊢[PRAAx] ap2 (sumF f) (rank K (succ i) y) x ≐
      ap2 (sumF f) (rank K i y) x + sg (inst2 K i y) * inst2 f (rank K i y) x := by
  ipra_rw [rank_succ]
  ipra_cases (sg_cases (inst2 K i y)) as [drop,keep]
  · ipra_rw [drop,add_zero,zero_mul,add_zero]
  · ipra_rw [keep,← succ_eq_add_one,one_mul]
    exact sum_succ' _ _ _

theorem filtered_sum (K f g : PTm 2) (P y x : PTm n)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift P) ⟶
      inst2 g (var 0) (Syn.shift x) ≐ sg (inst2 K (var 0) (Syn.shift y)) *
        inst2 f (rank K (var 0) (Syn.shift y)) (Syn.shift x))) :
    Γ ⊢[PRAAx] ap2 (sumF f) (rank K P y) x ≐ ap2 (sumF g) P x := by
  ipra_induct_upto P using [rank]
  · ipra_rw [rank_zero,sum_zero,sum_zero]
  · ipra_step [ih,hi] using [rank]
    refine (rank_sum_succ K f _ _ _).eqTrans ?_
    exact (congrAdd ih (h.allOpen.wk.wk.impE hi).eqSymm).eqTrans (sum_succ' g _ _).eqSymm

#print axioms filtered_sum

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
