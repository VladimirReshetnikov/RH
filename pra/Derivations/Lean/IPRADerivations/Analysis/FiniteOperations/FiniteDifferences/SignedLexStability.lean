import IPRADerivations.Analysis.FiniteOperations.FiniteDifferences.SignedComparisonVariation
import IPRADerivations.Foundations.SignedLexBit

/-! # Stability of a signed lexicographic test

The two weak orders at each coordinate determine all prefix ties.
This also covers empty prefixes and nonstandard lengths. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RowVariation

open_ipra
open LeanProofs.IPRA.Foundations
open GeneratedModels (theory)
open GeneratedModels.TermHull (bounded)
open ModelCompleteness (PRAModel)
open SignedLex (weakBit sameBit agreeBit lexBit sameBody_at lexBody_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem weak_product (f : ZT 2) (X Y j : PTm n) :
    Γ ⊢[PRAAx] weakBit f X Y j * weakBit f Y X j ≐ sameBit f X Y j := by
  let a := SignedLex.entry f X j
  let b := SignedLex.entry f Y j
  exact (congrMul (selector_le a b) (selector_le b a)).eqSymm.eqTrans (selector_eq a b)

theorem lexBit_le (f : ZT 2) (X Y C : PTm n) :
    Γ ⊢[PRAAx] le (lexBit f X Y C) one :=
  .orE (SignedLex.lexBit_cases f X Y C)
    (le_congr Prf.hyp0.eqSymm (.eqRefl _) (zero_le _)) (Order.le_of_eq Prf.hyp0)

variable {M : PRAModel} {x : M.V} {C X Y U V : PTm 1} {f : ZT 2}

private theorem product_on {F : PTm 2} {z w : PTm 1}
    (rows : ∀ j, lt j C ∈ theory M x → (inst2 F j z ≐ inst2 F j w) ∈ theory M x) :
    (ap2 (prodF F) C z ≐ ap2 (prodF F) C w) ∈ theory M x := by
  have all := bounded M x (inst2 F (var 0) (Syn.shift z) ≐
    inst2 F (var 0) (Syn.shift w)) trivial C (by
      simp only [Fm.subst_eq,subst_inst2,Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift]
      exact rows)
  exact ipra_fact [all] => prod_congr_bounded _ _ _ _ _ all

theorem lexBit_stable
    (left : ∀ j, lt j C ∈ theory M x → (weakBit f X Y j ≐ weakBit f U V j) ∈ theory M x)
    (right : ∀ j, lt j C ∈ theory M x → (weakBit f Y X j ≐ weakBit f V U j) ∈ theory M x) :
    (lexBit f X Y C ≐ lexBit f U V C) ∈ theory M x := by
  unfold SignedLex.lexBit
  apply product_on
  intro j hj
  have eq : (agreeBit f X Y j ≐ agreeBit f U V j) ∈ theory M x := by
    unfold SignedLex.agreeBit
    apply product_on
    intro k hk
    have low := ipra_fact [hk,hj] => lt_of_lt_of_le hk (le_of_lt hj)
    ipra_derive [a := left k low,b := right k low]
    refine (sameBody_at f X Y k).eqTrans (.eqTrans ?_ (sameBody_at f U V k).eqSymm)
    exact (weak_product f X Y k).eqSymm.eqTrans
      ((congrMul a b).eqTrans (weak_product f U V k))
  ipra_derive [eq,a := left j hj]
  refine (lexBody_at f X Y j).eqTrans (.eqTrans ?_ (lexBody_at f U V j).eqSymm)
  exact congrMonus (.eqRefl one) (congrMul
    (congrMonus (.eqRefl one) (congrMonus (.eqRefl one) eq))
    (congrMonus (.eqRefl one) a))

#print axioms weak_product
#print axioms lexBit_le
#print axioms lexBit_stable

end LeanProofs.IPRA.Analysis.RowVariation
