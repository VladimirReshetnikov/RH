import IPRADerivations.Combinatorics.BinomialIdentities

/-! # The linear coefficient of a positive binomial power -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Combinatorics.BinomialIdentities

open_ipra
open LeanProofs.IPRA.Combinatorics.Binomial (binom bden bden_pos quo_of_eq)
open LeanProofs.IPRA.Analysis.Products (fact)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem binom_one (m : PTm n) (hm : Γ ⊢[PRAAx] le one m) :
    Γ ⊢[PRAAx] binom m one ≐ m := by
  refine quo_of_eq (bden_pos _ _) ?_
  have f : Γ ⊢[PRAAx] fact one ≐ one :=
    (fact_succ zero zero).eqTrans ((Common.mul_one_right _).eqTrans (fact_zero zero))
  have hi := Common.pos_of_one_le hm
  have d := (congrMonus hi (.eqRefl one)).eqTrans
    ((succ_monus_succ (pred m) zero).eqTrans (monus_zero _))
  have eq := (congrMul f (congrAp2 factF d (.eqRefl zero))).eqTrans (one_mul _)
  exact (congrAp2 factF hi (.eqRefl zero)).eqTrans
    ((fact_succ (pred m) zero).eqTrans (congrMul eq.eqSymm hi.eqSymm))

#print axioms binom_one

end LeanProofs.IPRA.Combinatorics.BinomialIdentities
