import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalRegularAffineNorm

/-! # Transport a norm along an affine line

A computed column may use different rational codes from the
affine expression. Both integral columns have the same signed
determinant numerator up to integer equality. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalAffineDeterminant

open_ipra
open LeanProofs.IPRA.IntOrder (zabs_congr)
open RationalIntegralAdjugate (weight)
open RationalIntegralBlocks (integerBasis integerRect)
open RationalMatrixAlgebra (matEq)
open RationalStarAlgebraTraceForm (regRep)

theorem norm_on_line {Γ : List (Fm PTm 1)} {E P Q d X i : PTm 1}
    (basis : Γ ⊢[PRAAx] integerBasis E d)
    (hp : Γ ⊢[PRAAx] integerRect P d one) (hq : Γ ⊢[PRAAx] integerRect Q d one)
    (hx : Γ ⊢[PRAAx] integerRect X d one) (eq : Γ ⊢[PRAAx] matEq X (column P Q d i) d one) :
    Γ ⊢[PRAAx] weight (regRep E d X) d ≐ weight (regRep E d (column P Q d i)) d := by
  have h := regular_numerator (Γ := Γ) (X := X) E P Q d i (var 0)
  simp only [inst1_var] at h
  exact (zabs_congr (ZT.toZ_eq (h basis hp hq hx eq))).eqTrans
    (regular_weight i basis hp hq).eqSymm

#print axioms norm_on_line

end LeanProofs.IPRA.Analysis.RationalAffineDeterminant
