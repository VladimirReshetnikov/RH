import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalPerpendicularColumns
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalFlagShear

/-! # One isometry acting along two flags

On the perpendicular space of either initial column list the motion
adds a combination of those columns and fixes the list pointwise.
The two lists may have different spans. -/

set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 18000

namespace LeanProofs.IPRA.Analysis.RationalCayley

open_ipra
open GaussianRationalSyntheticBounds (subst_natCode)
open RationalBlockTriangular (matAdd subst_matAdd zeroMat subst_zeroMat)
open RationalDivision (subst_reciprocal)
open RationalLocalInversion (subst_scaleMat)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricGram subst_metricGram subst_matSub subst_metricAdjoint)
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalSymmetricFactorization (symmetric)
open RationalTailSystem (commonShear)

variable {n : ℕ} {Γ : List (Fm PTm n)} {G M W A B U V X d w k r : PTm n}

ipra_subst shear [transform,side,lift,half,subst_matMul,subst_matAdd,subst_matSub,
  subst_identityMat,subst_metricAdjoint,subst_scaleMat,subst_reciprocal,subst_natCode]

def actionAt (G W A U d w k : PTm n) :=
  Fm.all (perpendicular (Syn.shift G) (Syn.shift A) (var 0) (Syn.shift d) (Syn.shift w)
      (Syn.shift k) ⟶
    matEq (matMul (Syn.shift W) (var 0) (Syn.shift d) (Syn.shift d) (Syn.shift k))
      (matAdd (var 0) (matMul (Syn.shift A)
        (matMul (Syn.shift U) (var 0) (Syn.shift w) (Syn.shift d) (Syn.shift k))
        (Syn.shift d) (Syn.shift w) (Syn.shift k)) (Syn.shift d) (Syn.shift k))
      (Syn.shift d) (Syn.shift k))

def actsAlong (G W A U d w : PTm n) :=
  matEq (matMul W A d d w) A d w ⋏
    Fm.all (actionAt (Syn.shift G) (Syn.shift W) (Syn.shift A) (Syn.shift U)
      (Syn.shift d) (Syn.shift w) (var 0))

ipra_subst actionAt [Syn.shift_subst,Syn.subst_shift,subst_perpendicular,subst_matEq,
  subst_matMul,subst_matAdd]
ipra_subst actsAlong [Syn.shift_subst,Syn.subst_shift,subst_actionAt,subst_matEq,subst_matMul]

theorem action_on_columns (act : Γ ⊢[PRAAx] actsAlong G W A U d w)
    (perp : Γ ⊢[PRAAx] perpendicular G A X d w k) :
    Γ ⊢[PRAAx] matEq (matMul W X d d k)
      (matAdd X (matMul A (matMul U X w d k) d w k) d k) d k := by
  have all := act.andE₂
  have row : Γ ⊢[PRAAx] actionAt G W A U d w k := by
    ipra_elim all at k using [subst_actionAt]
  ipra_elim row at X with [perp] using [actionAt,subst_perpendicular,subst_matEq,
    subst_matMul,subst_matAdd]

theorem shear_acts (mm : Γ ⊢[PRAAx] matEq (matMul M M d d d) (zeroMat d d) d d)
    (iso : Γ ⊢[PRAAx] matEq (metricGram G M d d) (zeroMat d d) d d)
    (fac : Γ ⊢[PRAAx] matEq M (matMul A U d w d) d d)
    (nil : Γ ⊢[PRAAx] matEq (matMul U A w d w) (zeroMat w w) w w)
    (sub : Γ ⊢[PRAAx] matEq (metricGram G A d w) (zeroMat w w) w w) :
    Γ ⊢[PRAAx] actsAlong G (shear G M d) A U d w := by
  refine .andI (factor_fixes mm iso fac nil sub) ?_
  unfold actionAt
  ipra_enter [perp] with [mm,iso,fac] using [subst_shear,subst_matEq,subst_matMul,
    subst_metricGram,subst_zeroMat,subst_matAdd,subst_perpendicular]
  exact factor_apply mm iso fac perp

theorem common_action (sym : Γ ⊢[PRAAx] symmetric G d)
    (nz : Γ ⊢[PRAAx] nonzero (determinant G d))
    (small : Γ ⊢[PRAAx] le w r)
    (pa : Γ ⊢[PRAAx] perpendicular G A A d w r)
    (pb : Γ ⊢[PRAAx] perpendicular G B B d w r)
    (both : Γ ⊢[PRAAx] commonShear A B U V d w) :
    let W := shear G (matMul A U d w d) d
    Γ ⊢[PRAAx] matEq (metricGram G W d d) G d d ⋏
      actsAlong G W A U d w ⋏ actsAlong G W B V d w := by
  intro W
  have a := isotropic_prefix small pa
  have b := isotropic_prefix small pb
  have mm := factor_square_zero both.andE₂.andE₁
  have iso := factor_isotropic U a
  exact .andI (shear_isometry sym nz mm iso)
    (.andI (shear_acts mm iso (matEq_refl _ _ _) both.andE₂.andE₁ a)
      (shear_acts mm iso both.andE₁ both.andE₂.andE₂ b))

#print axioms action_on_columns
#print axioms shear_acts
#print axioms common_action

end LeanProofs.IPRA.Analysis.RationalCayley
