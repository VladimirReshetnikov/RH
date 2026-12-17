import IPRADerivations.Core.RewriteTactics
import IPRADerivations.Core.CommonLemmas
import IPRADerivations.Core.Permutation
import IPRADerivations.Core.Pairing

/-! # Exact integer roots and equality tests on square indices -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Foundations.ExactSquare

open_ipra exports

variable {k : ℕ} {Γ : List (Fm PTm k)}

theorem isqrt_square (n : PTm k) : Γ ⊢[PRAAx] isqrt (n * n) ≐ n :=
  isqrt_unique (le_refl _)
    (lt_congr (.eqRefl _) (congrMul (succ_eq_add_one _) (succ_eq_add_one _))
      (Common.sq_lt_sq (le_refl (succ n))))

theorem square_index_eqb {d j r : PTm k} (hd : Γ ⊢[PRAAx] d ≐ succ r * succ r) :
    Γ ⊢[PRAAx] eqb d (succ j * succ j) ≐ eqb r j := by
  refine (Common.congrEqb hd (.eqRefl _)).eqTrans ?_
  refine Permutation.eqb_swap (.impI (.impI ?_)) (.impI ?_)
  · exact .impE Prf.hyp1 (congrMul (congrSucc Prf.hyp0) (congrSucc Prf.hyp0))
  · exact succ_inj (Common.eq_of_sq_eq Prf.hyp0)

theorem root_of_square {d x : PTm k} (h : Γ ⊢[PRAAx] d ≐ pw x two) :
    Γ ⊢[PRAAx] isqrt d ≐ x :=
  (congrAp1 isqrtF (h.eqTrans (Common.pw_two x))).eqTrans (isqrt_square x)

theorem exact_square {d x : PTm k} (h : Γ ⊢[PRAAx] d ≐ pw x two) :
    Γ ⊢[PRAAx] pw (isqrt d) two ≐ d := by
  ipra_rw [root_of_square h]
  exact h.eqSymm

#print axioms square_index_eqb
#print axioms exact_square

end LeanProofs.IPRA.Foundations.ExactSquare
