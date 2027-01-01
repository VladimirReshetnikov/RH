import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalMonicKernel

/-! In positive degree, a multiplier fixing the first basis vector has
constant coefficient one, so its coefficient column is nonzero. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalMonicKernel

open_ipra
open GaussianPolynomialMultiplicationMatrix (slot slot_range slot_complement)
open GaussianRationalCurveFibers (gaussian_one_nonzero)
open GaussianRationalLagrangeCardinals (delta_equal)
open GaussianScalarColumnSelection (cell_congr)
open RationalColumnComposition (first at_first)
open RationalCompanionMatrix (unit bit_delta)
open RationalGaussianEmbedding (scalarOne)
open RationalMonicAction (action)
open RationalMonicReadback (first_cell)
open RationalSquareComposition (lift)

variable {n : ℕ} {Γ : List (Fm PTm n)} {F G m : PTm n}

theorem nonzero_of_first_unit (hm : Γ ⊢[PRAAx] le one m)
    (h : Γ ⊢[PRAAx] first (action F G m) (lift (unit m) m) m) :
    Γ ⊢[PRAAx] neg (zeroAt G m) := by
  have hs := slot_range m zero hm
  have e := (first_cell F G m (slot m zero) hs).eqSymm.eqTrans
    ((cell_congr (.eqRefl _) (slot_complement m zero hm) (.eqRefl zero)).eqTrans (at_first h hm))
  have u := (RationalScalarDiagonal.lookup scalarOne m zero zero hm hm).eqTrans
    ((bit_delta zero zero).eqTrans (delta_equal zero zero (.eqRefl zero)))
  exact .impI (gaussian_one_nonzero.impE ((e.eqTrans u).eqSymm.wk.eqTrans
    (at_cell G m _ Prf.hyp0 hs.wk)))

#print axioms nonzero_of_first_unit

end LeanProofs.IPRA.Analysis.RationalMonicKernel
