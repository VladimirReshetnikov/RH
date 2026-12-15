import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalMonicRepresentation

/-! Prime integrality of two coefficient lists passes to their
product modulo a monic integral polynomial. Read each coefficient
from the first column of the product of the integral actions. -/

set_option autoImplicit false
set_option maxHeartbeats 620000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRemainder

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianPolynomialMultiplicationMatrix (slot slot_range)
open GaussianPolynomialMonicCompanion (rowShape)
open Primes (prime)
open RationalArithmetic (guard_congr)
open RationalDeterminantPrimeIntegral (integralMatrix subst_integralMatrix)
open RationalMatrixProductDeterminant (product product_cell)
open RationalMonicScalarNorm (multiplicationMatrix)
open RationalMonicSplitProduct (productRemainder)
open RationalPolynomialBuffersGaussianEmbedding (canonical_equal_of_embedding)
open RationalPolynomialMonicHornerReductionGaussianEmbedding (remainder_coefficient_well_formed)
open RationalRowSpanGaussianEmbedding (matrix_lookup)
open RationalMonicAction (action)
open RationalIntegralMatrixIteration (at_cell)
open RationalSquareComposition (same lift get trans symm compose lift_product)
open RationalMonicReadback (first_cell)
open RationalMonicRepresentation (represented)
open RationalIntegralBuffers (transfer)
open RationalIntegralCompanion (rows)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem recover (p F G H m B C : PTm n)
    (act : Γ ⊢[PRAAx] same (action F (productRemainder F G H m) m) (lift (product B C m) m) m)
    (int : Γ ⊢[PRAAx] integralMatrix p (product B C m) m) :
    Γ ⊢[PRAAx] rows p (productRemainder F G H m) m := by
  unfold rows
  ipra_enter [hi] with [act,int] using [subst_integralMatrix]
  ipra_scope i sh Δ shifting [F,G,H,m,B,C]
  have hs := slot_range m' i hi
  have hm := le_trans (Common.one_le_succ _) hi
  have e := (first_cell F' (productRemainder F' G' H' m') m' i hi).eqSymm.eqTrans
    ((get act hs hm).eqTrans (matrix_lookup _ _ _ _ _ hs hm))
  have ok := guard_congr (product_cell B' C' m' (slot m' i) zero hs hm)
    (RationalFiniteSum.sum_well_formed _ _ _)
  exact transfer _ (canonical_equal_of_embedding _ _
    (remainder_coefficient_well_formed _ _ _ _ _ _ _ _ hi (zero_le _)) ok e)
    (at_cell _ _ _ _ _ int hs hm)

theorem remainder (p F G H m : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hm : Γ ⊢[PRAAx] le one m) (len : Γ ⊢[PRAAx] length F ≐ m)
    (hf : Γ ⊢[PRAAx] rowShape F m zero) (hg : Γ ⊢[PRAAx] rowShape G m zero)
    (hh : Γ ⊢[PRAAx] rowShape H m zero)
    (f : Γ ⊢[PRAAx] rows p F m) (g : Γ ⊢[PRAAx] rows p G m) (h : Γ ⊢[PRAAx] rows p H m) :
    Γ ⊢[PRAAx] rows p (productRemainder F G H m) m := by
  let B := multiplicationMatrix F G m
  let C := multiplicationMatrix F H m
  have a := RationalMonicAction.product F G H m hm len hf
  have b := compose (symm (represented F G m hm hf hg)) (symm (represented F H m hm hf hh))
  have c := trans a (trans b (symm (lift_product B C m)))
  exact recover p F G H m B C c (RationalIntegralMatrixIteration.compose p B C m hp
    (RationalIntegralMultiplicationMatrix.matrix _ _ _ _ hp hm hf hg f g)
    (RationalIntegralMultiplicationMatrix.matrix _ _ _ _ hp hm hf hh f h))

#print axioms remainder

end LeanProofs.IPRA.Analysis.RationalIntegralRemainder
