import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalQuadraticTrace
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalNegacyclicOrder

/-! # An integral adjugate for the quadratic trace metric -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.Analysis.RationalQuadratic

open_ipra

open LeanProofs.IPRA.Foundations.BackwardViability (bit_of_lt_two)
open GaussianPolynomialDeterminantTerms (subst_cell)
open GaussianRationalSyntheticBounds (natCode_order)
open RationalArgmin (rationalLE_congr subst_rationalLE)
open RationalArithmetic (subst_add)
open RationalBorderScale (border subst_border)
open RationalDeterminantOrder (border_diag_at diagLe)
open RationalNegacyclic (border_off)
open GaussianRationalSyntheticBounds (natCode subst_natCode)
open RationalArithmetic (add multiply negative subst_negative)
open RationalGaussianEmbedding (scalarZero scalarOne subst_scalarZero subst_scalarOne)
open RationalMatrixAlgebra
open RationalTwoByTwo

variable {n : ℕ} {Γ : List (Fm PTm n)}

variable {c d : PTm n}

def adjugate (c : PTm n) :=
  square (natCode (two*c)) (negative scalarOne) (negative scalarOne) (natCode two)

ipra_subst adjugate [subst_square,subst_natCode,subst_negative,subst_scalarOne]

theorem scaled_border (d : PTm n) : Γ ⊢[PRAAx] matEq (scaled d) (border d two) two two := by
  have ne : Γ ⊢[PRAAx] neg ((zero : PTm n) ≐ one) := Common.ne_of_lt (le_refl one)
  exact of_entries
    ((at00 _ _ _ _).eqTrans (border_diag_at _ low).eqSymm)
    ((at01 _ _ _ _).eqTrans (border_off _ low high ne).eqSymm)
    ((at10 _ _ _ _).eqTrans (border_off _ high low (Order.ne_symm ne)).eqSymm)
    ((at11 _ _ _ _).eqTrans (border_diag_at _ high).eqSymm)

theorem times_adjugate (disc : Γ ⊢[PRAAx] d+one ≐ two*two*c) :
    Γ ⊢[PRAAx] matEq (matMul (metric c) (adjugate c) two two two) (border d two) two two := by
  have diag : Γ ⊢[PRAAx] add (natCode (two*two*c)) (negative scalarOne) ≐ natCode d := by
    ipra_rw [← disc] using [subst_add,subst_natCode]
    ipra_natcode
  refine matEq_trans ?_ (scaled_border d)
  unfold metric adjugate scaled
  apply RationalTwoByTwo.product <;> unfold dot
  · exact Prf.eqTrans (by ipra_natcode) diag
  · ipra_natcode
  · ipra_natcode
  · exact Prf.eqTrans (by ipra_natcode) diag

theorem capped (hc : Γ ⊢[PRAAx] le (two*c) d) (hd : Γ ⊢[PRAAx] le two d) :
    Γ ⊢[PRAAx] diagLe (adjugate c) (border d two) two := by
  unfold diagLe
  ipra_enter [hi] with [hc,hd] using [subst_rationalLE,subst_cell,subst_adjugate,subst_border]
  ipra_rcases bit_of_lt_two hi as l | r with [hc,hd]
  · ipra_rw [l] using [subst_rationalLE,subst_cell]
    exact rationalLE_congr (at00 _ _ _ _).eqSymm (border_diag_at _ low).eqSymm (natCode_order _ _ hc)
  · ipra_rw [r] using [subst_rationalLE,subst_cell]
    exact rationalLE_congr (at11 _ _ _ _).eqSymm (border_diag_at _ high).eqSymm (natCode_order _ _ hd)

#print axioms times_adjugate
#print axioms capped

end LeanProofs.IPRA.Analysis.RationalQuadratic
