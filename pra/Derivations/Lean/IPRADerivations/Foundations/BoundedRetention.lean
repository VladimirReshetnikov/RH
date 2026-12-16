import IPRADerivations.Foundations.BoundedSyntax
import IPRADerivations.Core.CommonLemmas
import IPRADerivations.Core.RewriteTactics

/-! # Nonzero tests and positive indices of retained entries -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Foundations.BoundedSyntax

open_ipra

variable {n m : ℕ} {Γ : List (Fm PTm n)}

theorem bit_nonzero_iff (A : BFm m) (xs : Fin m → PTm n) :
    Γ ⊢[PRAAx] Fm.iff (neg (bit A xs ≐ zero)) ((formula A).subst xs) := by
  refine .iffI (.impI ?_) (.impI (.impI ?_))
  · exact .orE (bit_cases A xs) (.botE _ (.impE Prf.hyp1 .hyp0))
      ((bounded_reflection A xs).iffMp .hyp0)
  exact .impE ((bit_zero_iff A xs).iffMp .hyp0) .hyp1

theorem ne_of_complement {a b : PTm n} (h : Γ ⊢[PRAAx] monus one (eqb a b) ≐ one) :
    Γ ⊢[PRAAx] neg (a ≐ b) :=
  .impI (succ_ne_zero' _ (h.wk.eqSymm.eqTrans (Common.eqb_compl_zero_of_eq Prf.hyp0)))

theorem scaled_index_injective (v a b : PTm n) (hv : Γ ⊢[PRAAx] le one v)
    (ha : Γ ⊢[PRAAx] neg (a ≐ zero)) (hb : Γ ⊢[PRAAx] neg (b ≐ zero))
    (equal : Γ ⊢[PRAAx] succ (monus a one * v) ≐ succ (monus b one * v)) :
    Γ ⊢[PRAAx] a ≐ b := by
  have hExp := Common.mul_cancel_eq (Common.pos_of_one_le hv)
    ((mul_comm v (monus a one)).eqTrans ((succ_inj equal).eqTrans (mul_comm (monus b one) v)))
  ipra_rw [eq_monus_one_add_one ha, eq_monus_one_add_one hb, hExp]

#print axioms bit_nonzero_iff
#print axioms ne_of_complement
#print axioms scaled_index_injective

end LeanProofs.IPRA.Foundations.BoundedSyntax
