import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalMonicCommutation
import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalMonicRemainderCode
import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalMonicReadback

/-! Recover exact product-remainder identities from equal actions.
Read the first column in reverse order and use the canonical rational
representatives produced by the remainder program. -/

set_option autoImplicit false
set_option maxHeartbeats 410000

namespace LeanProofs.IPRA.Analysis.RationalMonicProductIdentity

open_ipra
open RationalMonicCommutation (commute)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianPolynomialDeterminantTerms (cell)
open GaussianPolynomialMonicCompanion (rowShape)
open GaussianPolynomialMultiplicationMatrix (slot_range)
open RationalMonicSplitProduct (productRemainder subst_productRemainder)
open RationalNormalForm (wellFormed)
open RationalPolynomialBuffersGaussianEmbedding (canonical_equal_of_embedding)
open RationalPolynomialMonicHornerReductionGaussianEmbedding (remainder_coefficient_well_formed)
open RationalMonicRemainderCode (cells)
open RationalMonicAction (action subst_action)
open RationalSquareComposition (same symm trans subst_same)
open RationalMonicReadback (first_cell)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem canonical (F G H m i : PTm n) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] wellFormed (cell (productRemainder F G H m) i zero) :=
  remainder_coefficient_well_formed _ _ _ _ _ _ _ _ hi (zero_le _)

private theorem read (F G H J K m i : PTm n) (hi : Γ ⊢[PRAAx] lt i m)
    (e : Γ ⊢[PRAAx] same (action F (productRemainder F G H m) m)
      (action F (productRemainder F J K m) m) m) :
    Γ ⊢[PRAAx] cell (productRemainder F G H m) i zero ≐ cell (productRemainder F J K m) i zero := by
  have b := RationalSquareComposition.get e (slot_range m i hi) (le_trans (Common.one_le_succ i) hi)
  exact canonical_equal_of_embedding _ _ (canonical F G H m i hi) (canonical F J K m i hi)
    ((first_cell F _ m i hi).eqSymm.eqTrans (b.eqTrans (first_cell F _ m i hi)))

theorem equal_products (F G H J K m : PTm n)
    (e : Γ ⊢[PRAAx] same (action F (productRemainder F G H m) m)
      (action F (productRemainder F J K m) m) m) :
    Γ ⊢[PRAAx] productRemainder F G H m ≐ productRemainder F J K m := by
  apply RationalMonicRemainderCode.product
  unfold cells
  ipra_enter [hi] with [e] using [subst_same,subst_action,subst_productRemainder]
  exact read _ _ _ _ _ _ _ hi e

theorem swap (F G H m : PTm n) (hm : Γ ⊢[PRAAx] le one m)
    (len : Γ ⊢[PRAAx] length F ≐ m) (hf : Γ ⊢[PRAAx] rowShape F m zero) :
    Γ ⊢[PRAAx] productRemainder F G H m ≐ productRemainder F H G m :=
  equal_products F G H H G m (trans (RationalMonicAction.product F G H m hm len hf)
    (trans (commute F G H m) (symm (RationalMonicAction.product F H G m hm len hf))))

#print axioms equal_products
#print axioms swap

end LeanProofs.IPRA.Analysis.RationalMonicProductIdentity
