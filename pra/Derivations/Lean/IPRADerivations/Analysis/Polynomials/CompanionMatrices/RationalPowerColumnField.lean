import IPRADerivations.Analysis.LinearAlgebra.Local.RationalKernelCoordinates
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalBlockAlgebraDeterminant
import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalMonicDomain
import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalPowerColumnAction

/-! # Field multiplication on the power basis

Two monic presentations with the same embedded coefficients have
the same rational multiplication operators. If these operators belong
to a regular field algebra, multiplication has no zero divisors. -/

set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 1200000

namespace LeanProofs.IPRA.Analysis.RationalPowerColumn

open_ipra
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianPolynomialDeterminantTerms (subst_cell)
open GaussianPolynomialMonicCompanion (rowShape)
open GaussianPolynomialMultiplicationMatrix (slot slot_range slot_complement)
open RationalArgmin (subst_rationalEq)
open RationalBlockAlgebraDeterminant (isRatField isRatField_zero_or_nonzero_inRegAlg)
open RationalBlockTriangular (zeroMat subst_zeroMat zeroMat_at matMul_zero_left matMul_zero_right)
open RationalCyclicAction (matEq_of_lift)
open RationalGaussianEmbedding (embed_congr embed_equal embed_zero rational_equal_of_embed)
open RationalMatrixAlgebra
open RationalMonicAction (action)
open RationalMonicKernel (zeroAt subst_zeroAt at_cell)
open RationalMonicRepresentation (represented)
open RationalMonicScalarNorm (multiplicationMatrix)
open RationalMonicSplitProduct (productRemainder)
open RationalRowSpanGaussianEmbedding (matrix)
open RationalSquareComposition (same subst_same trans symm)
open RationalStarAlgebraTraceForm (inRegAlg stdCol)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E u F C G H m : PTm n}

theorem operator_change (G : PTm n) (hm : Γ ⊢[PRAAx] le one m)
    (hc : Γ ⊢[PRAAx] rowShape C m zero) (hf : Γ ⊢[PRAAx] rowShape F m zero)
    (e : Γ ⊢[PRAAx] matrix C m one ≐ matrix F m one) :
    Γ ⊢[PRAAx] matEq (operator C G m) (operator F G m) m m := by
  have a := operator_lift C G m hm hc
  unfold action at a
  ipra_rw [e] at a using [subst_same,GaussianMonicProductMatrixOrbit.subst_sourceMatrix]
  exact matEq_of_lift (trans a (symm (operator_lift F G m hm hf)))

theorem operator_readback (hm : Γ ⊢[PRAAx] le one m)
    (hc : Γ ⊢[PRAAx] rowShape C m zero) (hf : Γ ⊢[PRAAx] rowShape F m zero)
    (hg : Γ ⊢[PRAAx] rowShape G m zero)
    (e : Γ ⊢[PRAAx] matrix C m one ≐ matrix F m one) :
    Γ ⊢[PRAAx] matEq (operator C G m) (multiplicationMatrix F G m) m m :=
  matEq_trans (operator_change G hm hc hf e)
    (matEq_of_lift (trans (operator_lift F G m hm hf) (symm (represented F G m hm hf hg))))

theorem ascending_zero (h : Γ ⊢[PRAAx] zeroAt G m) :
    Γ ⊢[PRAAx] matEq (ascending G m) (zeroMat m one) m one := by
  unfold matEq matEqRow
  ipra_enter [hi,hj] with [h] using [subst_rationalEq,subst_cell,subst_ascending,subst_zeroMat,subst_zeroAt]
  ipra_scope [i,_] _ _ shifting [G,m]
  ipra_rw [Order.eq_zero_of_lt_one hj] using [subst_rationalEq,subst_cell]
  apply rational_equal_of_embed
  exact (embed_congr (ascending_at G' hi)).eqTrans
    ((at_cell G' m' _ h (slot_range _ i hi)).eqTrans
      ((embed_congr (zeroMat_at _ _ _ _ hi (le_refl one))).eqTrans embed_zero).eqSymm)

theorem zero_of_ascending (h : Γ ⊢[PRAAx] matEq (ascending G m) (zeroMat m one) m one) :
    Γ ⊢[PRAAx] zeroAt G m := by
  unfold zeroAt
  ipra_enter [hi] with [h] using [subst_matEq,subst_ascending,subst_zeroMat,subst_cell,RationalGaussianEmbedding.subst_embed,GaussianRationalHorner.subst_qzero]
  ipra_scope i _ _ shifting [G,m]
  have hs := slot_range _ _ hi
  have e := (ascending_at G' hs).eqTrans
    (cell_congr (.eqRefl G') (slot_complement m' i hi) (.eqRefl zero))
  exact (embed_congr e.eqSymm).eqTrans ((embed_equal _ _ (matEq_at h hs (le_refl one))).eqTrans
    ((embed_congr (zeroMat_at _ _ _ _ hs (le_refl one))).eqTrans embed_zero))

theorem zero_of_operator (hm : Γ ⊢[PRAAx] le one m) (hf : Γ ⊢[PRAAx] rowShape F m zero)
    (z : Γ ⊢[PRAAx] matEq (operator F G m) (zeroMat m m) m m) :
    Γ ⊢[PRAAx] zeroAt G m :=
  zero_of_ascending (matEq_trans (matEq_symm (operator_first F G m hm hf))
    (matEq_trans (matMul_congr_left (stdCol m zero) m m one z) (matMul_zero_left _ _ _ _)))

theorem field_factors (hm : Γ ⊢[PRAAx] le one m) (len : Γ ⊢[PRAAx] length F ≐ m)
    (hf : Γ ⊢[PRAAx] rowShape F m zero) (field : Γ ⊢[PRAAx] isRatField E u m)
    (reg : Γ ⊢[PRAAx] inRegAlg E u m (operator F G m))
    (z : Γ ⊢[PRAAx] zeroAt (productRemainder F G H m) m) :
    Γ ⊢[PRAAx] zeroAt G m ⋎ zeroAt H m := by
  have prod := matEq_trans (operator_mul F G H m hm len hf) (ascending_zero z)
  ipra_cases isRatField_zero_or_nonzero_inRegAlg field reg as [hz,nz] with [hm,hf,prod]
  · exact .orI₁ (zero_of_operator hm hf hz)
  exact .orI₂ (zero_of_ascending (RationalKernelProduct.cancel_left nz
    (matEq_trans prod (matEq_symm (matMul_zero_right m m one _)))))

#print axioms operator_change
#print axioms operator_readback
#print axioms ascending_zero
#print axioms zero_of_ascending
#print axioms zero_of_operator
#print axioms field_factors

end LeanProofs.IPRA.Analysis.RationalPowerColumn
