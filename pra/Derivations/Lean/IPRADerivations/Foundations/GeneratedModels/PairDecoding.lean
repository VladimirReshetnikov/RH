import IPRADerivations.Core.OffsetOrder
import IPRADerivations.Foundations.GeneratedModels.Membership
import IPRADerivations.Foundations.QuotientCoordinates

/-! # Decoding rectangular indices and adjacent pairs at a model point -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Foundations.GeneratedModels

open_ipra
open ModelCompleteness (PRAModel)

variable {M : PRAModel} {x : M.V}

theorem decode_rectangle {b n q : PTm 1} (hb : lt b (n * q) ∈ theory M x)
    (hq : le one q ∈ theory M x) :
    ∃ i j, lt i n ∈ theory M x ∧ lt j q ∈ theory M x ∧ (b ≐ i * q + j) ∈ theory M x := by
  obtain ⟨hi,hj⟩ := mem_and_iff.mp (ipra_fact [hb] => QuotientCoordinates.bounds n q b hb)
  refine ⟨quo b q,rem b q,hi,hj,?_⟩
  ipra_derive [hq]
  exact (div_mod_at (x := b) (Common.pos_of_one_le hq)).andE₁.eqTrans
    (congrAdd (mul_comm _ _) (.eqRefl _))

theorem decode_pair {a d r : PTm 1} (dim : (d ≐ two * r) ∈ theory M x)
    (ha : lt a d ∈ theory M x) :
    ∃ b, lt b r ∈ theory M x ∧
      ((a ≐ b * two + zero) ∈ theory M x ∨ (a ≐ b * two + one) ∈ theory M x) := by
  have bound := ipra_fact [ha,dim] => lt_congr (.eqRefl a) (dim.eqTrans (mul_comm two r)) ha
  obtain ⟨b,j,hb,hj,eq⟩ := decode_rectangle bound (of_derivation .nil Common.one_le_two)
  refine ⟨b,hb,?_⟩
  rcases mem_or_iff.mp (ipra_fact [hj] => Order.lt_succ_cases hj) with low | high
  · exact .inl (ipra_fact [eq,low] => eq.eqTrans (congrAdd (.eqRefl _) (Order.eq_zero_of_lt_one low)))
  · exact .inr (ipra_fact [eq,high] => eq.eqTrans (congrAdd (.eqRefl _) high))

#print axioms decode_rectangle
#print axioms decode_pair

end LeanProofs.IPRA.Foundations.GeneratedModels
