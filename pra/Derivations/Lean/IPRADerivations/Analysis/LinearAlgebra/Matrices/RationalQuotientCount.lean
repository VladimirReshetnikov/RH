import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalQuotientRemoval
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalBlockCount
import IPRADerivations.Core.OrderTactics

/-! # The dimension of a quotient after removing a summand

The trace of a projector in the regular representation counts every
field pivot h times. Cancel this positive factor to compute the drop
in dimension. The endpoint tests detect a zero map and a full image. -/

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 18000

namespace LeanProofs.IPRA.Analysis.RationalQuotientRemoval

open_ipra
open LeanProofs.IPRA.OrderTactics (ne_zero_of_one_le one_le_of_ne_zero)
open GaussianRationalSyntheticBounds (natCode subst_natCode natCode_add)
open RationalAlgebra (add_congr)
open RationalBlockAlgebraDeterminant
open RationalBlockRank (count count_dimensions left_inverse_of_count rank)
open RationalBlockTriangular (zeroMat)
open RationalDivision (rationalEq_of_eq)
open RationalIdentityMetric (sym pivots)
open RationalIndependentColumns (idempotent idempotent_trace selected_rank_of_zero zero_of_selected_rank)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matTrace)
open RationalOrthogonalBasis (natCode_inj)
open RationalStarAlgebraTraceForm (isRatAlg)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E a A Q R m u v h : PTm n}

theorem remove_block (alg : Γ ⊢[PRAAx] isRatAlg E a h)
    (hq : Γ ⊢[PRAAx] isBlockAlgMat E a m m h Q)
    (hr : Γ ⊢[PRAAx] isBlockAlgMat E a m m h R) :
    Γ ⊢[PRAAx] isBlockAlgMat E a m m h (remove Q R (m*h)) :=
  isBlockAlgMat_sub hq (isBlockAlgMat_matMul alg hr hq)

theorem trace_count (field : Γ ⊢[PRAAx] isRatField E a h)
    (hq : Γ ⊢[PRAAx] isBlockAlgMat E a m m h Q)
    (q : Γ ⊢[PRAAx] idempotent Q (m*h)) :
    Γ ⊢[PRAAx] matTrace Q (m*h) ≐ natCode (h*count Q m m h) := by
  have e := rank field hq (sym _) (pivots _)
  ipra_rw [← e] using [subst_natCode]
  exact idempotent_trace _ _ _ (sym _) (pivots _) q

theorem remove_count (hh : Γ ⊢[PRAAx] le one h) (field : Γ ⊢[PRAAx] isRatField E a h)
    (hq : Γ ⊢[PRAAx] isBlockAlgMat E a m m h Q)
    (hr : Γ ⊢[PRAAx] isBlockAlgMat E a m m h R)
    (q : Γ ⊢[PRAAx] idempotent Q (m*h)) (r : Γ ⊢[PRAAx] idempotent R (m*h))
    (qr : Γ ⊢[PRAAx] matEq (matMul Q R (m*h) (m*h) (m*h)) R (m*h) (m*h)) :
    Γ ⊢[PRAAx] count (remove Q R (m*h)) m m h + count R m m h ≐ count Q m m h := by
  have hu := remove_block (isRatField_comm field).andE₁ hq hr
  have tr := add_congr (trace_count field hu (remove_idempotent q r qr)) (trace_count field hr r)
  refine Common.mul_cancel_eq (Common.pos_of_one_le hh) ((mul_add _ _ _).eqTrans ?_)
  exact natCode_inj (rationalEq_of_eq ((natCode_add _ _).eqSymm.eqTrans
    (tr.eqSymm.eqTrans ((remove_trace qr).eqTrans (trace_count field hq q)))))

theorem count_pos (hh : Γ ⊢[PRAAx] le one h) (field : Γ ⊢[PRAAx] isRatField E a h)
    (ha : Γ ⊢[PRAAx] isBlockAlgMat E a u v h A) :
    Γ ⊢[PRAAx] Fm.iff (le one (count A u v h)) (neg (matEq A (zeroMat (u*h) (v*h)) (u*h) (v*h))) := by
  have e := rank field ha (sym _) (pivots _)
  refine .iffI ?_ ?_
  · ipra_enter [pos,z] with [e,hh]
    have eq := e.eqSymm.eqTrans (selected_rank_of_zero (sym _) (pivots _) z)
    exact (ne_zero_of_one_le pos).impE
      (Common.mul_cancel_eq (Common.pos_of_one_le hh) (eq.eqTrans (mul_zero h).eqSymm))
  · ipra_enter [live] with [e]
    apply one_le_of_ne_zero
    ipra_enter [z] with [live,e]
    exact live.impE (zero_of_selected_rank (sym _) (pivots _)
      (e.eqTrans ((congrMul (.eqRefl h) z).eqTrans (mul_zero h))))

theorem count_lt (hh : Γ ⊢[PRAAx] le one h) (field : Γ ⊢[PRAAx] isRatField E a h)
    (hq : Γ ⊢[PRAAx] isBlockAlgMat E a m m h Q)
    (q : Γ ⊢[PRAAx] idempotent Q (m*h))
    (proper : Γ ⊢[PRAAx] neg (matEq Q (identityMat (m*h)) (m*h) (m*h))) :
    Γ ⊢[PRAAx] lt (count Q m m h) m := by
  have bound := (count_dimensions hh field hq).andE₁
  ipra_rcases lt_or_le (count Q m m h) m as small | full with [bound,field,hq,q,proper]
  · exact small
  have inv := left_inverse_of_count field hq (le_antisymm bound full)
  exact .botE _ (proper.impE (matEq_trans (matEq_symm (matMul_inverse_pair_left Q (m*h) inv))
    (matEq_trans (matMul_congr_right _ _ _ _ q) inv)))

#print axioms remove_block
#print axioms trace_count
#print axioms remove_count
#print axioms count_pos
#print axioms count_lt

end LeanProofs.IPRA.Analysis.RationalQuotientRemoval
