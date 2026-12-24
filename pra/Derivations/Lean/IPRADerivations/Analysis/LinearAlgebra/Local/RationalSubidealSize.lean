import IPRADerivations.Analysis.LinearAlgebra.Local.RationalIdealRows

/-! # Relative sizes in a chain of full ideals

For A contained in C, the coordinate matrix of A in C has
absolute determinant [C : A]. The relative size of an element
of A increases by this factor when computed in C. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open RationalCosetCode (columnsIn factorMatrix subst_factorMatrix factor_of_columns
  latticeMem product_of_code_zero latticeMem_image weight_factor)
open RationalIntegralAdjugate (weight subst_weight)
open RationalIntegralBlocks (integerRect)
open RationalMatrixAlgebra (matEq_symm)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E e d D A C Z : PTm n}

def relativeIndex (C A d : PTm n) := weight (factorMatrix C A d d) d

ipra_subst relativeIndex [subst_weight,subst_factorMatrix]

theorem subideal_index (a : Γ ⊢[PRAAx] fullIdeal E A d)
    (c : Γ ⊢[PRAAx] fullIdeal E C d) (inc : Γ ⊢[PRAAx] columnsIn C A d d) :
    Γ ⊢[PRAAx] le one (relativeIndex C A d) ⋏ (weight C d * relativeIndex C A d ≐ weight A d) := by
  have f := factor_of_columns c.andE₁ c.andE₂.andE₁ a.andE₁ inc
  have eq := weight_factor c.andE₁ f.andE₁ a.andE₁ f.andE₂
  exact .andI (OrderTactics.one_le_of_mul_right (a := weight C d)
    (le_congr (.eqRefl _) eq.eqSymm a.andE₂.andE₁)) eq

theorem subideal_member (ord : Γ ⊢[PRAAx] orderData E e d D)
    (a : Γ ⊢[PRAAx] fullIdeal E A d) (c : Γ ⊢[PRAAx] fullIdeal E C d)
    (inc : Γ ⊢[PRAAx] columnsIn C A d d) (iz : Γ ⊢[PRAAx] integerRect Z d one)
    (mz : Γ ⊢[PRAAx] latticeMem A d Z) :
    Γ ⊢[PRAAx] latticeMem C d Z ⋏
      (relativeSize E C d Z ≐ relativeIndex C A d * relativeSize E A d Z) := by
  have f := factor_of_columns c.andE₁ c.andE₂.andE₁ a.andE₁ inc
  have w := product_of_code_zero a.andE₁ a.andE₂.andE₁ iz mz
  have hit := latticeMem_image c.andE₁ c.andE₂.andE₁ ord.andE₂.andE₂.andE₂.andE₂
    f.andE₁ f.andE₂ w.andE₁ iz (matEq_symm w.andE₂)
  refine .andI hit (Common.mul_cancel_eq (Common.pos_of_one_le c.andE₂.andE₁) ?_)
  exact ipra_chain [ideal_relative_exact ord c iz hit, ← ideal_relative_exact ord a iz mz,
    ← congrMul (subideal_index a c inc).andE₂ (.eqRefl (relativeSize E A d Z)), mul_assoc _ _ _]

#print axioms subst_relativeIndex
#print axioms subideal_index
#print axioms subideal_member

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
