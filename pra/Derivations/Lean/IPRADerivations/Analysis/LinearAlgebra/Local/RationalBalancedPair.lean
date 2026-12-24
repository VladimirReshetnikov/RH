import IPRADerivations.Analysis.LinearAlgebra.Local.RationalHeightSeparation
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalColumnHeightLaws

/-! # Separation relative to two balanced columns

When X and Y are balanced and have equal absolute norms, any
nonzero integral multiplier of X gives a product whose height
controls the larger of the two heights. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open RationalColumnHeight (height subst_height)
open RationalDeterminantFamily (boundedEntries)
open RationalIntegralBlocks (integerBasis integerRect)
open RationalStarAlgebraTraceForm (algMul)
open RationalBlockAlgebraDeterminant (isRatField)
open RationalOrthogonalBasis (vecZero)
open LeanProofs.IPRA.Foundations.RangeMaximum (maxT maxT_le)
open RationalColumnHeight (height_zero zero_of_height_zero)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E e d D X Y Z V C : PTm n}

def balanced (E d C X : PTm n) :=
  le (pw (height X d) d) (pw C d * norm E d X)

ipra_subst balanced [subst_height,subst_norm]

theorem pair_lower (field : Γ ⊢[PRAAx] isRatField E e d)
    (base : Γ ⊢[PRAAx] integerBasis E d) (cap : Γ ⊢[PRAAx] boundedEntries E d d D)
    (hd : Γ ⊢[PRAAx] le one d) (ix : Γ ⊢[PRAAx] integerRect X d one)
    (bx : Γ ⊢[PRAAx] balanced E d C X) (by' : Γ ⊢[PRAAx] balanced E d C Y)
    (same : Γ ⊢[PRAAx] norm E d Y ≐ norm E d X)
    (iz : Γ ⊢[PRAAx] integerRect Z d one) :
    Γ ⊢[PRAAx] vecZero Z d ⋎
      le (maxT (height X d) (height Y d)) (C*factor d D*height (algMul E d X Z) d) := by
  ipra_rcases eq_or_ne (height Z d) zero as off | live with [field,base,cap,hd,ix,bx,by',same,iz]
  · exact .orI₁ (zero_of_height_zero off)
  have nz : _ ⊢[PRAAx] neg (vecZero Z d) := .impI (.impE live.wk (height_zero Prf.hyp0))
  exact .orI₂ (maxT_le (separated field base cap hd ix iz nz bx)
    (separated field base cap hd ix iz nz
      (le_congr (.eqRefl _) (congrMul (.eqRefl _) same) by')))

#print axioms subst_balanced
#print axioms pair_lower

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
