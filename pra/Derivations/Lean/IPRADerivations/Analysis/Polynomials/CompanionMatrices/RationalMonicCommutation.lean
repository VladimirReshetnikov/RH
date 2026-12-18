import IPRADerivations.Analysis.Polynomials.CompanionMatrices.GaussianMonicOrbitExchange
import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalMonicAction

/-! Multiplication by any two coefficient lists commutes inside
a common monic quotient, including repeated-root presentations. -/

set_option autoImplicit false
set_option maxHeartbeats 470000

namespace LeanProofs.IPRA.Analysis.RationalMonicCommutation

open_ipra
open GaussianMonicProductMatrixOrbit (sourceMatrix source_product_shifted_sum)
open GaussianPolynomialDeterminantTerms (cell)
open GaussianPolynomialMonicCompanion (rowShape)
open GaussianPolynomialMultiplicationMatrix (slot slot_range)
open GaussianRationalRightMapRank (right_map_cell)
open RationalBivariateGaussianEmbedding (embedded_row_shape)
open RationalGaussianEmbedding (embed scalarZero)
open RationalRowSpanGaussianEmbedding (matrix)
open RationalMonicAction (action subst_action)
open RationalSquareComposition (mul same sameRow subst_mul)
open GaussianMonicOrbitExchange (exchange)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem swap_cell (F G H m r j : PTm n)
    (hr : Γ ⊢[PRAAx] lt r m) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] cell (mul (action F G m) (action F H m) m) r j ≐
      cell (mul (action F H m) (action F G m) m) r j := by
  have hm := le_trans (Common.one_le_succ r) hr
  have hf := embedded_row_shape (Γ := Γ) F m zero
  have hg := embedded_row_shape (Γ := Γ) G m zero
  have hh := embedded_row_shape (Γ := Γ) H m zero
  let x := embed (scalarZero : PTm n)
  have a := source_product_shifted_sum _ _ _ _ _ _ _ x r j hm hf hg hh hr hj
  have b := source_product_shifted_sum _ _ _ _ _ _ _ x r j hm hf hh hg hr hj
  refine (right_map_cell _ _ _ _ _ _ _ hr hj).eqTrans ?_
  exact a.eqTrans ((exchange _ _ _ _ _ _ _ _ _ (slot_range _ _ hr)).eqTrans
    (b.eqSymm.eqTrans (right_map_cell _ _ _ _ _ _ _ hr hj).eqSymm))

theorem commute (F G H m : PTm n) :
    Γ ⊢[PRAAx] same (mul (action F G m) (action F H m) m) (mul (action F H m) (action F G m) m) m := by
  unfold same sameRow
  ipra_enter [hi,hj] using [subst_mul,subst_action]
  exact swap_cell _ _ _ _ _ _ hi hj

#print axioms commute

end LeanProofs.IPRA.Analysis.RationalMonicCommutation
