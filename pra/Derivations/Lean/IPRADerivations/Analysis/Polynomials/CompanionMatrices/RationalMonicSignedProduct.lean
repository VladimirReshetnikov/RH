import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianSignedAction
import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalMonicCommutation
import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalMonicLeadingResidues
import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalSignedPowerBasis
import IPRADerivations.Analysis.RationalArithmetic.Embeddings.GaussianSignedDivisibility

/-! # Signed columns in a monic quotient

The first column of multiplication by G records its coefficients in
ascending order. Multiplication by H on that column therefore computes
the coefficients of GH. For integral action matrices the signed program
tests divisibility of this remainder by any positive integer. -/

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.Analysis.RationalMonicAction

open_ipra
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianPolynomialMonicCompanion (rowShape)
open GaussianPolynomialMultiplicationMatrix (slot slot_range slot_complement)
open GaussianSignedAction (integers row reads code subst_reads subst_code product_read)
open GaussianSignedDivisibility (holds_of_zero zero_of_holds)
open RationalGaussianEmbedding (embed_congr)
open RationalMonicSplitProduct (productRemainder)
open RationalSignedPowerBasis (polynomial subst_polynomial cell_code)
open RationalSignedSquares (encode encode_at)
open RationalSquareComposition (get trans subst_same)
open LeanProofs.IPRA.ZB (testDiv actionArgs)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem read_at {A m x i : PTm n} {f : ZB}
    (r : Γ ⊢[PRAAx] reads A zero m f x) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] cell A i zero ≐ code (f.val i x) := by
  ipra_elim r at i with [hi] using [reads,subst_cell,subst_code,ZB.subst_val]

theorem reads_polynomial (f : ZB) (F m x : PTm n) :
    Γ ⊢[PRAAx] reads (action F (polynomial f m x) m) zero m f x := by
  unfold reads
  ipra_enter [hi] using [subst_action,subst_polynomial]
  ipra_scope i sh Δ
  have e := (cell_code f (sh m) (sh x) _ (slot_range _ i hi)).eqTrans
    (congrInst2 (encode f) (slot_complement _ i hi) (.eqRefl _))
  rw [encode_at] at e
  exact (action_first _ _ _ _ hi).eqTrans (embed_congr e)

theorem reads_product (f : ZB) (F H m x : PTm n)
    (hm : Γ ⊢[PRAAx] le one m) (len : Γ ⊢[PRAAx] length F ≐ m)
    (hf : Γ ⊢[PRAAx] rowShape F m zero) (ha : Γ ⊢[PRAAx] integers (action F H m) m) :
    Γ ⊢[PRAAx] reads (action F (productRemainder F (polynomial f m x) H m) m) zero m
      (ZB.action row f) (actionArgs m (action F H m) x) := by
  have r := product_read _ _ _ _ f x ha hm (reads_polynomial f F m x)
  have e := trans (product F (polynomial f m x) H m hm len hf)
    (RationalMonicCommutation.commute _ _ _ _)
  unfold reads
  ipra_enter [hi] with [e,r,hm] using [subst_same,subst_reads]
  exact (get e hi hm).eqTrans (read_at r hi)

theorem coefficients_criterion (f : ZB) (F G m x D : PTm n)
    (hd : Γ ⊢[PRAAx] le one D) (r : Γ ⊢[PRAAx] reads (action F G m) zero m f x) :
    Γ ⊢[PRAAx] Fm.iff (le one (testDiv f m x D)) (coefficientsZero G m D) := by
  refine .iffI ?_ ?_
  · unfold coefficientsZero
    ipra_enter [h,hi] with [hd,r] using [subst_reads,ZB.subst_testDiv]
    ipra_scope i sh Δ
    have hs := slot_range _ i hi
    have e := (RationalMonicReadback.first_cell _ _ _ _ hi).eqSymm.eqTrans (read_at r hs)
    exact holds_of_zero (f.val _ _) hd e (ZB.divides_at _ _ _ _ _ h hs)
  · ipra_enter [h] with [hd,r]
    refine ZB.testDiv_of_all _ _ _ _ ?_
    ipra_enter [hi] with [hd,r,h] using [subst_reads,subst_coefficientsZero]
    have e := (action_first _ _ _ _ hi).eqSymm.eqTrans (read_at r hi)
    exact zero_of_holds (f.val _ _) hd e (coefficient_zero_at _ _ _ _ h (slot_range _ _ hi))

theorem signed_product_criterion (f : ZB) (F H m x D : PTm n)
    (hd : Γ ⊢[PRAAx] le one D) (hm : Γ ⊢[PRAAx] le one m) (len : Γ ⊢[PRAAx] length F ≐ m)
    (hf : Γ ⊢[PRAAx] rowShape F m zero) (ha : Γ ⊢[PRAAx] integers (action F H m) m) :
    Γ ⊢[PRAAx] Fm.iff (le one (testDiv (ZB.action row f) m (actionArgs m (action F H m) x) D))
      (coefficientsZero (productRemainder F (polynomial f m x) H m) m D) :=
  coefficients_criterion _ _ _ _ _ _ hd (reads_product f F H m x hm len hf ha)

#print axioms reads_polynomial
#print axioms reads_product
#print axioms coefficients_criterion
#print axioms signed_product_criterion

end LeanProofs.IPRA.Analysis.RationalMonicAction
