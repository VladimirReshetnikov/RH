import IPRADerivations.Analysis.LinearAlgebra.Local.RationalIdealProducts
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalLatticeSpan
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalInversePair

/-! # Multiplication by a unit preserves a stable lattice

The action on the generators has integral coordinates for every
integral multiplier. For a unit, the coordinates of its inverse
give the opposite inclusion. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open RationalCosetCode (columnsIn factorMatrix subst_factorMatrix factor_of_columns
  subst_latticeMem latticeMem_congr code_zero_of_product sameLattice)
open RationalCoupled (algMul_comm)
open RationalIntegralAdjugate (weight subst_weight)
open RationalIntegralBlocks (integerBasis subst_integerBasis integerRect subst_integerRect
  integer_regular integer_mul)
open RationalLatticeBox (integer_column)
open RationalMatrixAlgebra
open RationalNegacyclic (integer_standard)
open RationalStarAlgebraTraceForm (isCommRatAlg subst_isCommRatAlg subst_colOfMat
  regRep subst_regRep matMul_stdCol regRep_algMul regRep_congr_matEq isRatAlg_leftUnit)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E e B d U W : PTm n}

def idealAction (E B d U : PTm n) := factorMatrix B (matMul (regRep E d U) B d d d) d d

ipra_subst idealAction [subst_factorMatrix,subst_matMul,subst_regRep]

theorem ideal_action_columns (comm : Γ ⊢[PRAAx] isCommRatAlg E e d)
    (base : Γ ⊢[PRAAx] integerBasis E d)
    (ib : Γ ⊢[PRAAx] integerRect B d d) (pb : Γ ⊢[PRAAx] le one (weight B d))
    (hd : Γ ⊢[PRAAx] le one d) (stable : Γ ⊢[PRAAx] stableLattice E B d)
    (iu : Γ ⊢[PRAAx] integerRect U d one) :
    Γ ⊢[PRAAx] columnsIn B (matMul (regRep E d U) B d d d) d d := by
  unfold columnsIn
  ipra_enter [hj] with [comm,base,ib,pb,hd,stable,iu] using [subst_isCommRatAlg,
    subst_integerBasis,subst_integerRect,subst_weight,subst_stableLattice,
    subst_latticeMem,subst_colOfMat,subst_matMul,subst_regRep]
  have iz := integer_standard hj
  have ix := integer_mul ib iz
  have mem := code_zero_of_product ib pb hd ix iz (matEq_refl _ _ _)
  refine latticeMem_congr ib pb hd (integer_product base ix iu)
    (integer_column (integer_mul (integer_regular base iu) ib) hj) ?_
    (ideal_product comm base ib pb hd stable ix mem iu)
  exact ipra_chain matEq_trans [
    algMul_comm comm _ _,
    matEq_symm (matMul_assoc _ _ _ _ _ _ _),
    matMul_stdCol _ _ _ _ hj]

theorem ideal_action (comm : Γ ⊢[PRAAx] isCommRatAlg E e d)
    (base : Γ ⊢[PRAAx] integerBasis E d)
    (ib : Γ ⊢[PRAAx] integerRect B d d) (pb : Γ ⊢[PRAAx] le one (weight B d))
    (hd : Γ ⊢[PRAAx] le one d) (stable : Γ ⊢[PRAAx] stableLattice E B d)
    (iu : Γ ⊢[PRAAx] integerRect U d one) :
    Γ ⊢[PRAAx] integerRect (idealAction E B d U) d d ⋏
      matEq (matMul B (idealAction E B d U) d d d) (matMul (regRep E d U) B d d d) d d :=
  factor_of_columns ib pb (integer_mul (integer_regular base iu) ib)
    (ideal_action_columns comm base ib pb hd stable iu)

theorem ideal_unit_action (comm : Γ ⊢[PRAAx] isCommRatAlg E e d)
    (base : Γ ⊢[PRAAx] integerBasis E d)
    (ib : Γ ⊢[PRAAx] integerRect B d d) (pb : Γ ⊢[PRAAx] le one (weight B d))
    (hd : Γ ⊢[PRAAx] le one d) (stable : Γ ⊢[PRAAx] stableLattice E B d)
    (inv : Γ ⊢[PRAAx] inversePair E e d U W) :
    Γ ⊢[PRAAx] sameLattice (matMul (regRep E d U) B d d d) B d
      (idealAction E B d W) (idealAction E B d U) := by
  have p := ideal_action comm base ib pb hd stable inv.andE₂.andE₁
  have q := ideal_action comm base ib pb hd stable inv.andE₁
  have cancel := ipra_chain matEq_trans [
    matEq_symm (regRep_algMul E e d U W comm.andE₁),
    regRep_congr_matEq (E := E) inv.andE₂.andE₂,
    isRatAlg_leftUnit comm.andE₁]
  exact .andI p.andE₁ (.andI q.andE₁ (.andI
    (matEq_trans (matMul_replace_right (regRep E d U) d p.andE₂)
      (matMul_inverse_pair_left B d cancel)) q.andE₂))

#print axioms subst_idealAction
#print axioms ideal_action_columns
#print axioms ideal_action
#print axioms ideal_unit_action

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
