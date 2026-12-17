import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalNegacyclicPairing
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalNegacyclicImaginary
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalNegacyclicIntegral
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceTensorOrder

/-! # A bounded trace order for Xʰ + 1 and the power of two factor -/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.Analysis.RationalNegacyclic

open_ipra

open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalSyntheticBounds (natCode)
open RationalAlgebra (multiply_congr)
open RationalArgmin (subst_rationalEq)
open RationalBorderScale (border subst_border)
open RationalCoupled (imaginary)
open RationalDeterminantOrder (border_diag_at dual_congr dual_scalar)
open RationalDivision (rationalEq_of_eq rationalEq_trans multiply_zero_right)
open RationalGaussianEmbedding (scalarZero)
open RationalLocalInversion (scaleMat_at)
open RationalMatrixAlgebra
open RationalMetricGraph (boundedOrder power_top)
open RationalStarAlgebraTraceForm (stdCol basisTraceGram subst_basisTraceGram)

variable {n : ℕ} {Γ : List (Fm PTm n)} {h i j : PTm n}

theorem border_off (N : PTm n) (hi : Γ ⊢[PRAAx] lt i h) (hj : Γ ⊢[PRAAx] lt j h)
    (ne : Γ ⊢[PRAAx] neg (i ≐ j)) : Γ ⊢[PRAAx] cell (border N h) i j ≐ scalarZero :=
  (scaleMat_at (natCode N) _ _ _ _ _ hi hj).eqTrans
    ((multiply_congr (.eqRefl _) (identityMat_off _ _ _ hi hj ne)).eqTrans (multiply_zero_right _))

theorem trace_metric (h : PTm n) :
    Γ ⊢[PRAAx] matEq (basisTraceGram (basis h) (conjugation h) h) (border h h) h h := by
  unfold matEq matEqRow
  ipra_enter [hi,hj] using [subst_cell,subst_rationalEq,subst_basisTraceGram,subst_basis,
    subst_conjugation,subst_border]
  ipra_scope [r,c] sh _
  ipra_rcases eq_or_ne r c as hit | off with [hi,hj]
  · ipra_rw [hit] using [subst_rationalEq,subst_cell]
    exact rationalEq_of_eq ((gram_diagonal hj).eqTrans (border_diag_at (sh h) hj).eqSymm)
  exact rationalEq_trans (gram_off hi hj off) (rationalEq_of_eq (border_off (sh h) hi hj off).eqSymm)

theorem order (hh : Γ ⊢[PRAAx] le one h) :
    Γ ⊢[PRAAx] boundedOrder (basis h) (stdCol h zero) (conjugation h) h (identityMat h) h h := by
  have dual := dual_congr (matEq_symm (trace_metric h)) (dual_scalar h hh)
  exact .andI hh (.andI (star hh) (.andI (integer_basis h) (.andI (integer_conjugation h)
    (.andI (power_top (basis_power h) hh) dual))))

theorem binary_order (e : PTm n) :
    let h := pw two (succ e)
    Γ ⊢[PRAAx] boundedOrder (basis h) (stdCol h zero) (conjugation h) h (identityMat h) h h ⋏
      imaginary (basis h) (stdCol h zero) (conjugation h) h (stdCol h (pw two e)) :=
  .andI (order (pw_one_le Common.one_le_two (succ e))) (binary_unit e)

#print axioms trace_metric
#print axioms order
#print axioms binary_order

end LeanProofs.IPRA.Analysis.RationalNegacyclic
