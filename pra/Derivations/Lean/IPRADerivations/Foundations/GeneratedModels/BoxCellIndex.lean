import IPRADerivations.Foundations.GeneratedModels.BoxCellWeight
import IPRADerivations.Foundations.FiniteSetExponential
import IPRADerivations.Foundations.QuotientCoordinates

/-! # Reading a single cell by its flat index -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Foundations.GeneratedModels

open_ipra
open ModelCompleteness (PRAModel)
open FiniteSetExponential (pair_fst pair_snd)

variable {M : PRAModel} {x : M.V}

private theorem coordinate_test {n : ℕ} {Γ : List (Fm PTm n)} (k l : PTm n) {q : PTm n}
    (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] eqb (quo k q) (quo l q) * eqb (rem k q) (rem l q) ≐ eqb k l := by
  ipra_cases (eq_or_ne k l) as [same,diff] with [hq]
  · exact (congrMul (eqb_of_eq (congrAp2 quoF same (.eqRefl q)))
      (eqb_of_eq (congrAp2 remF same (.eqRefl q)))).eqTrans
        ((one_mul one).eqTrans (eqb_of_eq same).eqSymm)
  · refine .eqTrans ?_ (eqb_of_ne diff).eqSymm
    exact .orE (QuotientCoordinates.quo_ne_or_rem_ne k l q hq diff)
      (mul_eq_zero_of_left (eqb_of_ne Prf.hyp0)) (mul_eq_zero_of_right (eqb_of_ne Prf.hyp0))

theorem cellBox_flat (k q : PTm 1) {i j : PTm 1} (hj : lt j q ∈ theory M x) :
    (inst3 (cellBox (quo k q) (rem k q)) i j (var 0) ≐ eqb k (i*q+j)) ∈ theory M x := by
  rw [cellBox_at]
  ipra_derive [hj]
  have pos := le_trans (Common.one_le_succ j) hj
  have hq := Common.pos_of_one_le pos
  exact (congrMul (Common.congrEqb (.eqRefl _) (pair_fst (i := i) hq hj))
    (Common.congrEqb (.eqRefl _) (pair_snd (i := i) hq hj))).eqSymm.eqTrans
      (coordinate_test k (i*q+j) pos)

theorem flat_hit (A : PTm 3) {i j k q : PTm 1}
    (hj : lt j q ∈ theory M x) (hit : (i*q+j ≐ k) ∈ theory M x) :
    (inst3 A (quo k q) (rem k q) (var 0) ≐ inst3 A i j (var 0)) ∈ theory M x := by
  ipra_derive [hj,hit]
  have hq := Common.pos_of_one_le (le_trans (Common.one_le_succ j) hj)
  exact congrInst3 A
    ((congrAp2 quoF hit.eqSymm (.eqRefl q)).eqTrans (pair_fst hq hj))
    ((congrAp2 remF hit.eqSymm (.eqRefl q)).eqTrans (pair_snd hq hj))
    (.eqRefl _)

#print axioms coordinate_test
#print axioms cellBox_flat
#print axioms flat_hit

end LeanProofs.IPRA.Foundations.GeneratedModels
