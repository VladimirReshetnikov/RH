import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalPowerColumn
import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalMonicActionDot

/-! # Multiplication by one basis power in a monic quotient

The power X^k selects column k of the multiplication action. Its
coefficients run in descending order, so column zero recovers the
original polynomial after reversing the order again. -/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 16000

namespace LeanProofs.IPRA.Analysis.RationalPowerColumn

open_ipra
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianPolynomialMonicCompanion (rowShape subst_rowShape)
open GaussianPolynomialMultiplicationMatrix (slot slot_range subst_slot)
open GaussianRationalFiberVandermonde (delta delta_canonical)
open GaussianRationalHorner (canonical)
open GaussianRationalLagrangeCardinals (delta_equal delta_unequal)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalSyntheticDivision (qone subst_qone)
open GaussianReciprocalHorner (qmul_one_right)
open GaussianScalarDiagonalDeterminant (diagonal subst_diagonal)
open RationalArgmin (rationalEq_congr subst_rationalEq)
open RationalColumnComposition (equal compose_at)
open RationalGaussianEmbedding (embed embed_congr embed_equal embed_one embed_zero rational_equal_of_embed)
open RationalMatrixAlgebra (matEq matEqRow subst_matEq matEq_at)
open RationalMonicAction (action subst_action action_first)
open RationalMonicReadback (first_cell)
open RationalMonicSplitProduct (productRemainder subst_productRemainder)
open RationalStarAlgebraTraceForm (stdCol subst_stdCol stdCol_diag stdCol_off)

variable {n : ℕ} {Γ : List (Fm PTm n)} {F m i k : PTm n}

theorem ascending_congr {G H : PTm n} (e : Γ ⊢[PRAAx] matEq G H m one) :
    Γ ⊢[PRAAx] matEq (ascending G m) (ascending H m) m one := by
  unfold matEq matEqRow
  ipra_enter [hi,hz] with [e] using [subst_cell,subst_rationalEq,subst_ascending,subst_matEq]
  ipra_rw [Order.eq_zero_of_lt_one hz] using [subst_rationalEq,subst_cell]
  exact rationalEq_congr (ascending_at _ hi).eqSymm (ascending_at _ hi).eqSymm
    (matEq_at e (slot_range _ _ hi) (le_refl one))

private theorem standard_delta (hi : Γ ⊢[PRAAx] lt i m) (hk : Γ ⊢[PRAAx] lt k m) :
    Γ ⊢[PRAAx] embed (cell (stdCol m k) i zero) ≐ delta i k := by
  ipra_rcases eq_or_ne i k as e | ne with [hi,hk]
  · exact (embed_congr (stdCol_diag _ _ _ hi hk e)).eqTrans
      (embed_one.eqTrans (delta_equal _ _ e).eqSymm)
  · exact (embed_congr (stdCol_off _ _ _ hi hk ne)).eqTrans
      (embed_zero.eqTrans (delta_unequal _ _ ne).eqSymm)

/-- Applying X^k to 1 gives column k of the identity. -/
theorem standard_column (F : PTm n) (hk : Γ ⊢[PRAAx] lt k m) :
    Γ ⊢[PRAAx] equal (action F (stdCol m (slot m k)) m) (diagonal qone m m) m zero k := by
  unfold equal
  ipra_enter [hi] with [hk] using [subst_cell,subst_action,subst_stdCol,subst_slot,
    subst_diagonal,subst_qone]
  ipra_scope i _ _ shifting [F,m,k]
  have e := matEq_at (ascending_standard hk) hi (le_refl one)
  exact ipra_chain Prf.eqTrans [
    action_first F' (stdCol m' (slot m' k')) m' i hi,
    embed_congr (ascending_at (stdCol m' (slot m' k')) hi).eqSymm,
    embed_equal _ _ e, standard_delta hi hk,
    (qmul_one_right _ (delta_canonical i k')).eqSymm,
    (RationalScalarComposition.entry qone m' i k' hi hk).eqSymm]

/-- The first column for G·X^k is column k for G. -/
theorem product_standard_at (G : PTm n) (len : Γ ⊢[PRAAx] length F ≐ m)
    (shape : Γ ⊢[PRAAx] rowShape F m zero)
    (hi : Γ ⊢[PRAAx] lt i m) (hk : Γ ⊢[PRAAx] lt k m) :
    Γ ⊢[PRAAx] cell (action F (productRemainder F G (stdCol m (slot m k)) m) m) i zero ≐
      cell (action F G m) i k := by
  have hm := le_trans (Common.one_le_succ k) hk
  have canon : Γ ⊢[PRAAx] canonical (cell (action F G m) i k) :=
    GaussianScalarDeterminant.evaluated_canonical _ _ _ _ _ hi hk
  exact ipra_chain Prf.eqTrans [
    RationalSquareComposition.get
      (RationalMonicAction.product F G (stdCol m (slot m k)) m hm len shape) hi hm,
    compose_at (action F G m) (standard_column F hk) hi hm hk,
    RationalScalarComposition.right (action F G m) qone m i k hi hk,
    qmul_commutative qone (cell (action F G m) i k), qmul_one_right _ canon]

/-- The reversed standard column for X^0 is a right unit on every input. -/
theorem product_unit (G : PTm n) (len : Γ ⊢[PRAAx] length F ≐ m)
    (shape : Γ ⊢[PRAAx] rowShape F m zero) :
    Γ ⊢[PRAAx] matEq (productRemainder F G (stdCol m (slot m zero)) m) G m one := by
  unfold matEq matEqRow
  ipra_enter [hi,hz] with [len,shape] using [subst_cell,subst_rationalEq,subst_productRemainder,
    subst_stdCol,subst_slot,subst_length,subst_rowShape]
  ipra_scope [i,z] _ _ shifting [F,G,m]
  ipra_rw [Order.eq_zero_of_lt_one hz] using [subst_rationalEq,subst_cell]
  have e := product_standard_at G' len shape (slot_range m' i hi)
    (k := zero) (le_trans (Common.one_le_succ i) hi)
  exact rational_equal_of_embed _ _ ((first_cell F' _ m' i hi).eqSymm.eqTrans
    (e.eqTrans (first_cell F' G' m' i hi)))

#print axioms ascending_congr
#print axioms standard_column
#print axioms product_standard_at
#print axioms product_unit

end LeanProofs.IPRA.Analysis.RationalPowerColumn
