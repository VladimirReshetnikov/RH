import IPRADerivations.Core.CommonLemmas
import IPRADerivations.Foundations.GeneratedModels.Derivations

/-! # A gap below one period vanishes when the totals agree modulo that period -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Foundations.GeneratedModels

open_ipra
open ModelCompleteness (PRAModel)

theorem zero_of_period_gap {M : PRAModel} {x : M.V} {i n a b c d : PTm 1}
    (hi : lt i n ∈ theory M x) (shift : (a ≐ b + i) ∈ theory M x)
    (h : (a + n * d ≐ b + n * c) ∈ theory M x) : (i ≐ zero) ∈ theory M x := by
  ipra_derive [hi,shift,h]
  have hn := Common.pos_of_one_le (lt_of_le_of_lt (zero_le i) hi)
  have small := (Division.div_mod_of_lt hn hi).andE₂
  refine small.eqSymm.eqTrans (Prf.eqTrans ?_ (rem_zero n))
  refine Division.rem_eq_of_add_mul_eq (i := d) (j := c) ?_
  ipra_lc natEq h - natEq shift

#print axioms zero_of_period_gap

end LeanProofs.IPRA.Foundations.GeneratedModels
