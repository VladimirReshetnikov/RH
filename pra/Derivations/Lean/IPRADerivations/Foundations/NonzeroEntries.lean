import IPRADerivations.Foundations.MasterCertificate
import IPRADerivations.Core.EvalTactics
import IPRADerivations.Core.LogicTactics
import IPRADerivations.Core.SubstCommand
import IPRADerivations.Core.SumOrder

/-! # Counting nonzero entries of a table

A nonzero code can carry arbitrary data. Multiplying the code by
a bit restricts the table and multiplies the indicator by that bit. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Foundations.NonzeroEntries

open_ipra
open MasterCertificate (entry subst_entry)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def body : PTm 2 := monus one (eqb (entry (var 1) (var 0)) zero)

def count (A Q : PTm n) := ap2 (sumF body) Q A
ipra_subst count

theorem body_at (A s : PTm n) :
    Γ ⊢[PRAAx] inst2 body s A ≐ monus one (eqb (entry A s) zero) := by
  ipra_eval [body,subst_entry]

theorem count_le (A Q : PTm n) : Γ ⊢[PRAAx] le (count A Q) Q := by
  refine le_congr (.eqRefl _) (Common.mul_one_right Q)
    (sum_le_uniform_bound body (x := A) ?_)
  ipra_enter [_hs]
  exact le_congr (body_at _ _).eqSymm (.eqRefl _) (Common.monus_le_self _ _)

theorem masked {b y : PTm n} (x : PTm n)
    (bit : Γ ⊢[PRAAx] b ≐ zero ⋎ b ≐ one) (read : Γ ⊢[PRAAx] y ≐ b*x) :
    Γ ⊢[PRAAx] monus one (eqb y zero) ≐ b*monus one (eqb x zero) := by
  ipra_rcases bit as off | active with [read]
  · exact (Common.eqb_compl_zero_of_eq (read.eqTrans (mul_eq_zero_of_left off))).eqTrans
      (mul_eq_zero_of_left off).eqSymm
  · have e := read.eqTrans ((congrMul active (.eqRefl _)).eqTrans (one_mul _))
    exact (congrMonus (.eqRefl _) (Common.congrEqb e (.eqRefl _))).eqTrans
      ((congrMul active (.eqRefl _)).eqTrans (one_mul _)).eqSymm

#print axioms subst_count
#print axioms body_at
#print axioms count_le
#print axioms masked

end LeanProofs.IPRA.Foundations.NonzeroEntries
