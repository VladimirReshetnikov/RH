import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalRankRestriction
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalRankZero

/-! # Rank and agreement of two linear maps

The equalizer dimension is the nullity of the difference. Restricting
to a smaller domain can increase its codimension in the original
space by at most the number of omitted dimensions. -/

set_option autoImplicit false
set_option maxHeartbeats 610000
set_option maxRecDepth 8100

namespace LeanProofs.IPRA.Analysis.RationalIndependentColumns

open_ipra
open RationalMatrixAlgebra
open RationalBlockTriangular (matAdd_zero_left matAdd_congr_matEq)
open RationalMatrixTraceAndProjectors (matSub matSub_congr_matEq matSub_self matAdd_sub_cancel)
open RationalSymmetricFactorization (symmetric positivePivots)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {G A B m k X C w s r c d e : PTm n}

theorem equal_of_zero_rank (sym : Γ ⊢[PRAAx] symmetric G m)
    (piv : Γ ⊢[PRAAx] positivePivots G m)
    (h : Γ ⊢[PRAAx] selectedRank G (matSub A B m k) m k ≐ zero) :
    Γ ⊢[PRAAx] matEq A B m k := by
  have z := zero_of_selected_rank sym piv h
  exact matEq_trans (matEq_symm (matAdd_sub_cancel A B m k))
    (matEq_trans (matAdd_congr_matEq z (matEq_refl _ _ _)) (matAdd_zero_left _ _ _))

theorem zero_rank_of_equal (sym : Γ ⊢[PRAAx] symmetric G m)
    (piv : Γ ⊢[PRAAx] positivePivots G m)
    (h : Γ ⊢[PRAAx] matEq A B m k) :
    Γ ⊢[PRAAx] selectedRank G (matSub A B m k) m k ≐ zero :=
  selected_rank_of_zero sym piv
    (matEq_trans (matSub_congr_matEq h (matEq_refl _ _ _)) (matSub_self _ _ _))

theorem full_equalizer (sym : Γ ⊢[PRAAx] symmetric G m)
    (piv : Γ ⊢[PRAAx] positivePivots G m) (hw : Γ ⊢[PRAAx] le one w)
    (ker : Γ ⊢[PRAAx] nullity G (matSub A B m (w*k)) m (w*k) ≐ w*r) :
    Γ ⊢[PRAAx] (monus k r ≐ zero ⟶ matEq A B m (w*k)) ⋏
      (matEq A B m (w*k) ⟶ monus k r ≐ zero) := by
  have rank := rank_from_nullity sym piv hw ker
  refine .andI (.impI ?_) (.impI ?_)
  · exact equal_of_zero_rank sym.wk piv.wk
      (rank.wk.eqTrans ((congrMul (.eqRefl _) Prf.hyp0).eqTrans (mul_zero _)))
  · have z := rank.wk.eqSymm.eqTrans (zero_rank_of_equal sym.wk piv.wk Prf.hyp0)
    have small := Common.mul_cancel_le hw.wk
      (le_congr z.eqSymm (mul_zero _).eqSymm (le_refl _))
    exact le_antisymm small (zero_le _)

theorem equalizer_codimension (sym : Γ ⊢[PRAAx] symmetric G m)
    (piv : Γ ⊢[PRAAx] positivePivots G m) (hw : Γ ⊢[PRAAx] le one w)
    (factor : Γ ⊢[PRAAx] matEq (matMul (matSub A B m (w*k)) C m (w*k) s) X m s)
    (width : Γ ⊢[PRAAx] s+w*e ≐ w*d)
    (ker : Γ ⊢[PRAAx] nullity G (matSub A B m (w*k)) m (w*k) ≐ w*r)
    (res : Γ ⊢[PRAAx] nullity G X m s ≐ w*c) :
    Γ ⊢[PRAAx] le d (c+monus k r+e) :=
  scaled_restriction sym piv hw factor width (rank_from_nullity sym piv hw ker) res

#print axioms full_equalizer
#print axioms equalizer_codimension

end LeanProofs.IPRA.Analysis.RationalIndependentColumns
