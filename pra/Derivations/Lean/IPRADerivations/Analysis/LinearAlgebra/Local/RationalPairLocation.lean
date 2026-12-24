import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPairExchange
import IPRADerivations.Foundations.GeneratedModels.Membership

/-! # Locating a pair after exchanging two blocks of rows -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalPairExchange

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory of_derivation mem_and_iff)
open RationalElementaryMatrices (swapIdx swapIdx_lt swapIdx_invol swapIdx_r)

variable {M : PRAModel} {x : M.V} {n q i j k l : PTm 1}

theorem locate (hi : lt i n ∈ theory M x) (hj : lt j q ∈ theory M x)
    (hk : lt k n ∈ theory M x) (hl : lt l q ∈ theory M x) :
    ∃ b, lt b (n * q) ∈ theory M x ∧
      (swapIdx zero (i * q + j) b ≐ k * q + l) ∈ theory M x ∧
      ((b ≐ zero) ∈ theory M x → (k ≐ i) ∈ theory M x ∧ (l ≐ j) ∈ theory M x) := by
  let b := swapIdx zero (i * q + j) (k * q + l)
  have hit : (swapIdx zero (i * q + j) b ≐ k * q + l) ∈ theory M x :=
    of_derivation .nil (swapIdx_invol _ _ _)
  refine ⟨b,?_,hit,?_⟩
  · ipra_derive [hi,hj,hk,hl]
    have ht := Order.mul_add_lt_mul hi hj
    exact swapIdx_lt _ _ _ _ (le_trans (Common.one_le_succ _) ht) ht (Order.mul_add_lt_mul hk hl)
  intro hb
  apply mem_and_iff.mp
  ipra_derive [hit,hb,hl,hj]
  have eq := hit.eqSymm.eqTrans (swapIdx_r zero (i * q + j) b hb)
  exact euclid_unique ((congrAdd (mul_comm q k) (.eqRefl l)).eqTrans
    (eq.eqTrans (congrAdd (mul_comm i q) (.eqRefl j)))) hl hj

#print axioms locate

end LeanProofs.IPRA.Analysis.RationalPairExchange
