import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.Reindexing.RationalFiberInverse
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalWeightSupport

/-! # Cancellation by a permutation on the support of a weighted row

Each row may have a different support, left inverse and sign law.
The extension by the identity is computed from the weights. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 24000

namespace LeanProofs.IPRA.Analysis.RationalMatrixFamilies

open_ipra
open RationalArgmin (left rationalEq subst_rationalEq)
open RationalBlockTriangular (matNeg subst_matNeg)
open RationalDivision (rationalEq_refl)
open RationalGaussianEmbedding (scalarZero subst_scalarZero)
open RationalMatrixAlgebra
open RationalPermutationSum (onFiber fiberData subst_fiberData permutes_of_forward onFiber_hit onFiber_miss)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {W F p q : PTm 2} {N k i m z x u : PTm n}

def weightSigns (W F p : PTm 2) (N k m z x u : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    neg (rationalEq (weightAt W (Syn.shift k) (var 0) (Syn.shift z)) scalarZero) ⟶
    matEq (inst2 F (inst2 p (var 0) (Syn.shift u)) (Syn.shift x))
      (matNeg (inst2 F (var 0) (Syn.shift x)) (Syn.shift m) (Syn.shift m)) (Syn.shift m) (Syn.shift m))

ipra_subst weightSigns [Syn.shift_subst,Syn.subst_shift,neg,subst_weightAt,subst_inst2,
  subst_rationalEq,subst_scalarZero,subst_matEq,subst_matNeg]

theorem supported_sign (h : Γ ⊢[PRAAx] weightLaw W p q N k z u)
    (signs : Γ ⊢[PRAAx] weightSigns W F p N k m z x u) (hi : Γ ⊢[PRAAx] lt i N) :
    let V := GaussianRationalFubini.rowBody (distributed W F)
    let y := pairT k (weightsData m z x)
    let j := inst2 (onFiber (liveWeight W) p) i (fiberData zero (pairT k z) u)
    Γ ⊢[PRAAx] matEq (inst2 V j y) (matNeg (inst2 V i y) m m) m m := by
  intro V y j
  let a := weightAt W k i z
  ipra_rcases eq_or_ne (left a scalarZero) (left scalarZero a) as nil | nz with [h,signs,hi]
  · have miss : (left a scalarZero ≐ left scalarZero a) :: Γ ⊢[PRAAx]
        neg (inst2 (liveWeight W) i (pairT k z) ≐ zero) :=
      .impI ((support_nonzero Prf.hyp0).impE nil.wk)
    have e := congrInst2 V (onFiber_miss p u miss) (.eqRefl y)
    refine matEq_trans (matEq_of_eq e) (distributed_sign (W := W) (F := F)
      (k := k) (i := i) (j := i) (z := z) (x := x) (rationalEq_refl _) ?_)
    exact .impI (.botE _ (Prf.hyp0.impE nil.wk))
  have live := support_hit (W := W) (k := k) (i := i) (z := z) nz
  have e := congrInst2 V (onFiber_hit p u live) (.eqRefl y)
  refine matEq_trans (matEq_of_eq e) (distributed_sign (F := F) (x := x)
    (weightLaw_at h hi nz).andE₂.andE₁ ?_)
  ipra_elim signs at i with [hi] using [weightSigns,neg,subst_weightAt,subst_inst2,
    subst_rationalEq,subst_scalarZero,subst_matEq,subst_matNeg]

theorem reverses_weighted (h : Γ ⊢[PRAAx] weightLaw W p q N k z u)
    (signs : Γ ⊢[PRAAx] weightSigns W F p N k m z x u) :
    Γ ⊢[PRAAx] reverses (GaussianRationalFubini.rowBody (distributed W F))
      (onFiber (liveWeight W) p) (onFiber (liveWeight W) q)
      N (pairT k (weightsData m z x)) m (fiberData zero (pairT k z) u) := by
  refine .andI (permutes_of_forward (support_law h)) ?_
  ipra_enter [hi] with [h,signs] using [subst_weightLaw,subst_weightSigns,subst_inst2,
    subst_matEq,subst_matNeg,subst_weightsData,subst_fiberData]
  have step := supported_sign h signs hi
  simpa only [GaussianRationalFubini.row_body_at] using step

#print axioms supported_sign
#print axioms reverses_weighted

end LeanProofs.IPRA.Analysis.RationalMatrixFamilies
