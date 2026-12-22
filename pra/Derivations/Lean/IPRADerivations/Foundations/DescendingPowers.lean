import IPRADerivations.Core.SumReflect
import IPRADerivations.Core.BinderTactics
import IPRADerivations.Core.RewriteTactics

/-! # Cleared geometric sums with a positive stride

For stride u = s+1 the powers at distances 1+ui below ur, with
i < r, are p^s times the powers of p^u in reverse order. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.GeometricSum

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}

private abbrev ratioBody : PTm 2 := pw (var 1) (var 0)

private theorem ratio_at (q i : PTm n) : inst2 ratioBody i q = pw q i := by
  simp [ratioBody,inst2]

private theorem descending_at (p s r i : PTm n) (hi : Γ ⊢[PRAAx] lt i r) :
    Γ ⊢[PRAAx] pw p (monus (succ s*r) (succ (succ s*i))) ≐
      pw p s * inst2 (rflBody ratioBody) i (pairT r (pw p (succ s))) := by
  have split : Γ ⊢[PRAAx] succ s*r ≐ succ (succ s*i) + (s + succ s*monus r (succ i)) := by
    ipra_lc 𝔞 (succ s) * natEq (eq_add_of_le hi)
  rw [inst2_rflBody,ratio_at]
  ipra_rw [fst_pair,snd_pair,split,add_monus',pw_add,pw_pow]

/-- A formula for any summand with the indicated bounded reads.
The coefficient I is specified by p^(s+1) = I+1. -/
theorem descending_powers (f : PTm 2) (p s r x : PTm n) {I : PTm n}
    (hI : Γ ⊢[PRAAx] pw p (succ s) ≐ I + one)
    (terms : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift r) ⟶
      inst2 f (var 0) (Syn.shift x) ≐ pw (Syn.shift p)
        (monus (succ (Syn.shift s)*Syn.shift r) (succ (succ (Syn.shift s)*var 0))))) :
    Γ ⊢[PRAAx] I * ap2 (sumF f) r x ≐ pw p s * monus (pw p (succ s*r)) one := by
  have scaled : Γ ⊢[PRAAx] ap2 (sumF f) r x ≐
      pw p s * ap2 (sumF ratioBody) r (pw p (succ s)) := by
    refine Prf.eqTrans ?_ (congrMul (.eqRefl _) (sum_reflect ratioBody r (pw p (succ s))).eqSymm)
    apply sum_scale_bounded
    ipra_enter [hi] using [subst_pairT,pw,subst_ap2]
    exact (terms.allOpen.wk.impE hi).eqTrans (descending_at _ _ _ _ hi)
  have total := (sum_eq_pow ratioBody r (pw p (succ s)) hI (by
    ipra_enter [_hi]
    rw [ratio_at]
    exact .eqRefl _)).eqTrans (pw_pow p (succ s) r)
  ipra_rw! [scaled,← total,add_monus]

#print axioms descending_powers

end LeanProofs.IPRA.GeometricSum
