import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalOrderPairing
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalReverseUnit
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalAntiTriangle

/-! # The leading coefficient pairing of a power basis is unimodular

Only products below the relation degree enter the argument. Reversing
the rows moves the leading coefficients onto the diagonal. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalMetricGraph

open_ipra
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalL1 (scalarAbs subst_scalarAbs)
open GaussianRationalSyntheticBounds (natCode)
open RationalAbsoluteProduct (abs_congr)
open RationalArgmin (rationalEq subst_rationalEq)
open RationalBorderScale (abs_natCode)
open RationalDivision (rationalEq_trans rationalEq_symm rationalEq_of_eq)
open RationalGaussianEmbedding (scalarZero scalarOne subst_scalarZero subst_scalarOne)
open RationalScalarDeterminantGaussianEmbedding (determinant subst_determinant)
open RationalStarAlgebraTraceForm (stdCol_diag stdCol_off)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E h t i j : PTm n}

private theorem power_cells (pow : Γ ⊢[PRAAx] powerBasis E (succ t))
    (hi : Γ ⊢[PRAAx] lt i (succ t)) (hj : Γ ⊢[PRAAx] lt j (succ t)) :
    let x := cell (coefficientPair E t (succ t)) i j
    Γ ⊢[PRAAx] (lt (i+j) t ⟶ rationalEq x scalarZero) ⋏
      (i+j ≐ t ⟶ rationalEq x scalarOne) := by
  have ht : Γ ⊢[PRAAx] lt t (succ t) := le_refl _
  refine .andI (.impI ?_) (.impI ?_)
  · have below : (lt (i+j) t :: Γ) ⊢[PRAAx] lt (i+j) t := .hyp0
    have low := Order.lt_succ_of_le (le_of_lt below)
    refine rationalEq_trans (power_entry pow.wk ht.wk hi.wk hj.wk low)
      (rationalEq_of_eq (stdCol_off _ _ _ ht.wk low ?_))
    exact .impI ((Common.ne_of_lt Prf.hyp1).impE Prf.hyp0.eqSymm)
  · have equal : ((i+j ≐ t) :: Γ) ⊢[PRAAx] i+j ≐ t := .hyp0
    have low := lt_congr equal.eqSymm (.eqRefl _) ht.wk
    exact rationalEq_trans (power_entry pow.wk ht.wk hi.wk hj.wk low)
      (rationalEq_of_eq (stdCol_diag _ _ _ ht.wk low Prf.hyp0.eqSymm))

theorem power_anti (pow : Γ ⊢[PRAAx] powerBasis E (succ t)) :
    Γ ⊢[PRAAx] antiUnit (coefficientPair E t (succ t)) t := by
  unfold antiUnit
  ipra_enter [hi,hj] with [pow] using [subst_powerBasis,subst_coefficientPair,subst_rationalEq,
    subst_cell,subst_scalarZero,subst_scalarOne]
  exact power_cells pow hi hj

theorem power_unit (pow : Γ ⊢[PRAAx] powerBasis E h) (size : Γ ⊢[PRAAx] h ≐ succ t) :
    Γ ⊢[PRAAx] rationalEq (scalarAbs (determinant (coefficientPair E t h) h)) (natCode one) := by
  ipra_rw [size] at pow using [subst_powerBasis]
  ipra_rw [size] using [subst_rationalEq,subst_scalarAbs,subst_determinant,subst_coefficientPair]
  exact rationalEq_trans (rationalEq_symm (reverse_volume _ _))
    (rationalEq_trans (abs_congr (reversed_det (power_anti pow))) (abs_natCode one))

#print axioms power_unit

end LeanProofs.IPRA.Analysis.RationalMetricGraph
