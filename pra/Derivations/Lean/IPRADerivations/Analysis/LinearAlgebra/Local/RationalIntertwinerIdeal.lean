import IPRADerivations.Analysis.LinearAlgebra.Local.RationalIntertwinerFactor
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalIdealCriterion

/-! # The annihilator of a rectangular matrix modulo m is an ideal

If L(Z) W = m R, then L(UZ) W = m L(U) R for every integral U.
Applying this to the standard basis proves stability of the lattice. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open RationalCosetCode (columnsIn latticeMem subst_latticeMem code_zero_of_product)
open RationalIntegralAdjugate (subst_weight)
open RationalIntegralBlocks (integerRect subst_integerRect integer_mul integer_regular)
open RationalMatrixAlgebra (subst_matMul matEq_refl matEq_trans matMul_congr_left matMul_replace_right)
open RationalMatrixScaling (scaleMat_mul_left)
open RationalNegacyclic (integer_standard)
open RationalSignedInteger (natCode)
open RationalStarAlgebraTraceForm (subst_colOfMat algMul regRep regRep_algMul)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E e d D W h m U Z : PTm n}

theorem intertwiner_left (ord : Γ ⊢[PRAAx] orderData E e d D)
    (iw : Γ ⊢[PRAAx] integerRect W d h) (hm : Γ ⊢[PRAAx] le one m)
    (iu : Γ ⊢[PRAAx] integerRect U d one) (iz : Γ ⊢[PRAAx] integerRect Z d one)
    (mz : Γ ⊢[PRAAx] latticeMem (intertwiner E W d m h) d Z) :
    Γ ⊢[PRAAx] latticeMem (intertwiner E W d m h) d (algMul E d U Z) := by
  have base := ord.andE₂.andE₁
  have f := intertwiner_factor ord iw hm iz mz
  refine intertwiner_member ord iw hm (integer_product base iu iz)
    (integer_mul (integer_regular base iu) f.andE₁) ?_
  exact ipra_chain matEq_trans [
    matMul_congr_left W d d h (regRep_algMul E e d U Z ord.andE₁.andE₁.andE₁),
    matMul_replace_right (regRep E d U) d f.andE₂,
    scaleMat_mul_left (natCode m) (regRep E d U) _ d d h]

theorem intertwiner_ideal (ord : Γ ⊢[PRAAx] orderData E e d D)
    (iw : Γ ⊢[PRAAx] integerRect W d h) (hm : Γ ⊢[PRAAx] le one m) :
    Γ ⊢[PRAAx] fullIdeal E (intertwiner E W d m h) d := by
  ipra_rcases intertwiner_full ord iw hm as ⟨ik,pk⟩
  refine .andI ik (.andI pk ?_)
  unfold stableLattice columnsIn
  ipra_enter [hi,hj] with [ord,iw,hm,ik,pk] using [subst_orderData,subst_integerRect,
    subst_weight,subst_intertwiner,subst_latticeMem,subst_colOfMat,subst_matMul,subst_basisAction]
  have ij := integer_standard hj
  have iz := integer_mul ik ij
  have mz := code_zero_of_product ik pk ord.andE₂.andE₂.andE₂.andE₂ iz ij (matEq_refl _ _ _)
  exact action_column_of_product ord ik pk hi hj
    (intertwiner_left ord iw hm (integer_standard hi) iz mz)

#print axioms intertwiner_left
#print axioms intertwiner_ideal

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
