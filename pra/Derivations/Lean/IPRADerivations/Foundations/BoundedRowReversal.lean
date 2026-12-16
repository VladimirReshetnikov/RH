import IPRADerivations.Foundations.BoundedPairOptimality

/-! # Exchange the two indices in a universally quantified filtered table -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Foundations.BoundedSyntax

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}

variable {K : PTm 2} {N x : PTm n} {P : Fm PTm (n+2)}

def onPairs (K : PTm 2) (N x : PTm n) (P : Fm PTm (n+2)) :=
  onRows K N x (onRows K (Syn.shift N) (Syn.shift x) P)

private theorem exchange :
    (fun i : Fin (n+2) => Syn.subst (Syn.inst (var 1 : PTm (n+2)))
      (Syn.subst (Syn.up (Syn.inst (var 0 : PTm (n+2))))
        (Syn.subst (Syn.up (Syn.up (fun i => var i.succ)))
          (Syn.up (Syn.up (fun i => var i.succ)) i)))) = swapPair := by
  funext i
  cases i using Fin.cases with
  | zero => rfl
  | succ i => cases i using Fin.cases <;> rfl

theorem onPairs_swap (ok : Γ ⊢[PRAAx] onPairs K N x P) :
    Γ ⊢[PRAAx] onPairs K N x (P.subst swapPair) := by
  unfold onPairs onRows at *
  have r := ok.shift.shift.allE (var 0)
  simp only [Fm.subst_imp,Fm.subst_all,subst_lt,subst_neg,Fm.subst_eq,subst_inst2,
    Syn.subst_var,PTm.subst_zero,Syn.up_zero,Syn.inst_zero,
    BoundedFormulas.subst_up_shift',Syn.subst_inst_shift] at r
  rw [List.map_map] at r
  ipra_enter [hi,ki,hj,kj]
  have h := ((r.wk.wk.wk.wk.impE hj).impE kj).allE (var 1)
  simp only [Fm.subst_imp,subst_lt,subst_neg,Fm.subst_eq,subst_inst2,
    Syn.subst_var,PTm.subst_zero,Syn.inst_zero,Syn.subst_inst_shift,Fm.subst_subst] at h
  rw [exchange] at h
  exact (h.impE hi).impE ki

#print axioms onPairs_swap

end LeanProofs.IPRA.Foundations.BoundedSyntax
