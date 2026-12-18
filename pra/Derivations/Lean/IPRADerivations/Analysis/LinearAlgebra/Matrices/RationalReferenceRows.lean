import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalRepeatedGram
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalDiscardedMoments

/-! # The sampled rows of the restricted error are translates of the Gram error -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 6400

namespace LeanProofs.IPRA.Analysis.RationalProjectedEnergy

open_ipra
open RationalSignedPairing (moved)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matSub subst_matSub matMul_sub_right matSub_congr_matEq)
open RationalMetricTraceInequalities (isMetricIsometry subst_isMetricIsometry
  matTrace_selfAdjoint_sq_eq_hsNormSq selfAdjoint_mul_adjoint_left selfAdjoint_id selfAdjoint_sub
  rectMetricAdjoint subst_rectMetricAdjoint)
open RationalMatrixFamilies (mass repeated_bound repeated_of_copies copies)
open RationalSymmetricFactorization (symmetric positivePivots symmetric_positive_nonzero)
open RationalArgmin (rationalLE rationalLE_congr)
open RationalArithmetic (multiply)
open RationalAlgebra (multiply_congr)
open GaussianRationalSyntheticBounds (natCode)

variable {n : ℕ} {Γ : List (Fm PTm n)}
open RationalMatrixFamilies (equivariant equivariant_at subst_equivariant)
open RationalMatrixAverages (defectBody defectData weighted)
open RationalMetricTraceInequalities (orthProjector)
open RationalSignedPairing (invariant squares mean meanData)

def sandwich (G H A W m s : PTm n) :=
  matMul (matMul (rectMetricAdjoint G H A m s) W s m m) A s m s

ipra_subst sandwich [subst_matMul,subst_rectMetricAdjoint]

def referenceRows (X V U : PTm 2) (G H A m s J t v x : PTm n) :=
  let D := sandwich (Syn.shift G) (Syn.shift H) (Syn.shift A)
    (inst2 U (var 0) (Syn.shift x)) (Syn.shift m) (Syn.shift s)
  let L := inst2 V (var 0) (Syn.shift v)
  Fm.all (lt (var 0) (Syn.shift J) ⟶
    matEq (inst2 X (var 0) (Syn.shift t)) (matSub D L (Syn.shift s) (Syn.shift s)) (Syn.shift s) (Syn.shift s) ⋏
    matEq D (matMul L (gramOp (Syn.shift G) (Syn.shift H) (Syn.shift A) (Syn.shift m) (Syn.shift s))
      (Syn.shift s) (Syn.shift s) (Syn.shift s)) (Syn.shift s) (Syn.shift s))

ipra_subst referenceRows [Syn.shift_subst,Syn.subst_shift]

theorem reference_at {X V U : PTm 2} {G H A m s J t v x i : PTm n}
    (h : Γ ⊢[PRAAx] referenceRows X V U G H A m s J t v x) (hi : Γ ⊢[PRAAx] lt i J) :
    let D := sandwich G H A (inst2 U i x) m s
    let L := inst2 V i v
    Γ ⊢[PRAAx] matEq (inst2 X i t) (matSub D L s s) s s ⋏
      matEq D (matMul L (gramOp G H A m s) s s s) s s := by
  dsimp only
  ipra_elim h at i with [hi] using [referenceRows,subst_sandwich,subst_matEq,subst_matSub,
    subst_matMul,subst_inst2,subst_gramOp]

theorem reference_copies {X V U E c l r F : PTm 2} {G H A m s J t v x M N e w a z : PTm n}
    (h : Γ ⊢[PRAAx] referenceRows (moved F X) V (moved F U) G H A m s J (pairT z t) v (pairT z x))
    (eq : Γ ⊢[PRAAx] equivariant X E c l r V F M H s N J t e w a v z) :
    Γ ⊢[PRAAx] copies (moved F X) V H (matSub (gramOp G H A m s) (identityMat s) s s) s J (pairT z t) v := by
  unfold copies
  ipra_enter [hi] with [h,eq] using [subst_pairT,subst_referenceRows,subst_equivariant,subst_isMetricIsometry,
    subst_matEq,subst_matMul,subst_matSub,subst_inst2,subst_gramOp,subst_identityMat]
  have d := reference_at h hi
  exact .andI (equivariant_at eq hi).andE₁ (difference_copy d.andE₁ (matEq_refl _ _ _) d.andE₂)

#print axioms reference_copies

end LeanProofs.IPRA.Analysis.RationalProjectedEnergy
