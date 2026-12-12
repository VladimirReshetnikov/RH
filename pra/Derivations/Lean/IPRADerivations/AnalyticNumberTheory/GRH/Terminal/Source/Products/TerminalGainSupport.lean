import IPRADerivations.Core.BinderTactics
import IPRADerivations.Core.SumTactics

/-! Bound the rounding charge on the finite support of the local gain
exponents, with one exceptional prime at or above the far cutoff. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGainSupport

open_ipra
open LeanProofs.IPRA.SumTactics (sum_const_of sum_split_of_le)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The charge at primes below the far cutoff (X) is at most (X L).
Only the charge at the exceptional prime (P) is added to that bound. -/
theorem budget (w : PTm 2) (X P x L B : PTm n)
    (hXP : Γ ⊢[PRAAx] le X P)
    (head : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift X) ⟶
      le (inst2 w (var 0) (Syn.shift x)) (Syn.shift L)))
    (gap : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift (monus P X)) ⟶
      (inst2 w (Syn.shift X+var 0) (Syn.shift x) ≐ zero)))
    (paid : Γ ⊢[PRAAx] le (X*L+inst2 w P x) B) :
    Γ ⊢[PRAAx] le (ap2 (sumF w) (succ P) x) B := by
  have hn := sum_le_uniform_bound w head
  have empty : Γ ⊢[PRAAx] ap2 (sumF (offB w)) (monus P X) (pairT X x) ≐ zero := by
    refine (sum_const_of (offB w) (monus P X) zero (pairT X x) ?_).eqTrans (mul_zero _)
    ipra_enter [small]
    exact (inst2_offB_pair w _ _ _).eqTrans (gap.allOpen.wk.impE (by simpa only [Syn.shift,PTm.subst_monus] using small))
  have pref := (sum_split_of_le w (x := x) hXP).eqTrans
    ((congrAdd (.eqRefl _) empty).eqTrans (add_zero _))
  have read := (sum_succ' w P x).eqTrans (congrAdd pref (.eqRefl _))
  exact le_congr read.eqSymm (.eqRefl _)
    (le_trans (add_le_add_right _ hn) paid)

#print axioms budget

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGainSupport
