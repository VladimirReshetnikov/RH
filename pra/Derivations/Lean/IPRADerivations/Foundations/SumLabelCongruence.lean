import IPRADerivations.Foundations.SumLabelFold

/-! # Changing the program that supplies a folded list of labels

Only indices below the length need to agree. No equations on the
combining operation are required. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Foundations.SumLabelFold

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem fold_congr (V : PTm 2) (op : PTm 3) (F G : PTm 2) (N x y w : PTm n)
    (row : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      inst2 F (var 0) (Syn.shift x) ≐ inst2 G (var 0) (Syn.shift y))) :
    Γ ⊢[PRAAx] fold V op F N x w ≐ fold V op G N y w := by
  ipra_induct_upto N using [subst_fold]
  · exact (fold_zero V op F x w).eqTrans (fold_zero V op G y w).eqSymm
  · ipra_step [ih,hi] using [subst_fold]
    refine (fold_succ V op F _ _ _).eqTrans (Prf.eqTrans ?_ (fold_succ V op G _ _ _).eqSymm)
    exact congrInst3 op ih (row.allOpen.wk.wk.impE hi) (.eqRefl _)

#print axioms fold_congr

end LeanProofs.IPRA.Foundations.SumLabelFold
