import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalQuarterTurn
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalIdentityMetric
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalIdentityTensorBounds
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalSplitCompression

/-! # Realification of rectangular matrices

The two rational matrices X,Y stand for X + iY. Their action on pairs
of real coordinates uses the identity and the quarter turn. Taking the
trace of the adjoint product then doubles the real Hilbert–Schmidt pairing. -/

set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 6800

namespace LeanProofs.IPRA.Analysis.RationalRealification

open_ipra
open GaussianRationalSyntheticBounds (natCode)
open RationalArithmetic (add multiply multiply_guard)
open RationalAlgebra (add_congr multiply_congr multiply_commutative)
open RationalNormalForm (normalize_fixed_point)
open RationalDivision (multiply_zero_right add_zero_right)
open RationalBlockTriangular (matAdd subst_matAdd matAdd_comm matAdd_congr_matEq matNeg transpose_identityMat)
open RationalMatrixAlgebra
open RationalMatrixAverages (shuffle)
open RationalMatrixTraceAndProjectors (matTrace matTrace_id matTrace_add matTrace_congr_matEq matSub subst_matSub)
open RationalMetricTraceInequalities (rectMetricAdjoint subst_rectMetricAdjoint rectMetricAdjoint_add
  hsInner hsNormSq)
open RationalIdentityMetric (sym pivots)
open RationalSymmetricFactorization (symmetric positivePivots symmetric_positive_nonzero)
open RationalKroneckerProduct (matKron subst_matKron matKron_congr_matEq matTrace_matKron
  matMul_matKron rectMetricAdjoint_matKron matKron_add_left matKron_sub_left matKron_neg_right
  product_id_right)
open RationalLocalExceptional (matMul_add_right matMul_add_left)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def realify (X Y m s : PTm n) :=
  matAdd (matKron X (identityMat two) m s two two) (matKron Y J m s two two) (m*two) (s*two)

def realPart (G H X Y V W m s r : PTm n) :=
  matAdd (matMul (rectMetricAdjoint G H X m s) V s m r)
    (matMul (rectMetricAdjoint G H Y m s) W s m r) s r

def imagPart (G H X Y V W m s r : PTm n) :=
  matSub (matMul (rectMetricAdjoint G H X m s) W s m r)
    (matMul (rectMetricAdjoint G H Y m s) V s m r) s r

ipra_subst realify [subst_matAdd,subst_matKron,subst_identityMat,subst_J]
ipra_subst realPart [subst_matAdd,subst_matMul,subst_rectMetricAdjoint]
ipra_subst imagPart [subst_matSub,subst_matMul,subst_rectMetricAdjoint]

theorem realify_congr {X Y V W m s : PTm n}
    (hx : Γ ⊢[PRAAx] matEq X V m s) (hy : Γ ⊢[PRAAx] matEq Y W m s) :
    Γ ⊢[PRAAx] matEq (realify X Y m s) (realify V W m s) (m*two) (s*two) :=
  matAdd_congr_matEq (matKron_congr_matEq hx (matEq_refl _ _ _))
    (matKron_congr_matEq hy (matEq_refl _ _ _))

theorem trace_realify (X Y m : PTm n) :
    Γ ⊢[PRAAx] matTrace (realify X Y m m) (m*two) ≐ multiply (natCode two) (matTrace X m) := by
  have x := (matTrace_matKron (Γ := Γ) X (identityMat two) m two).eqTrans
    ((multiply_congr (.eqRefl _) (matTrace_id two)).eqTrans (multiply_commutative _ _))
  have y := (matTrace_matKron (Γ := Γ) Y J m two).eqTrans
    ((multiply_congr (.eqRefl _) trace_J).eqTrans (multiply_zero_right _))
  exact (matTrace_add _ _ _).eqTrans ((add_congr x y).eqTrans
    ((add_zero_right _).eqTrans (normalize_fixed_point _ (multiply_guard _ _))))

theorem real_action (U X Y m s r : PTm n) :
    Γ ⊢[PRAAx] matEq (matMul (matKron U (identityMat two) m s two two)
      (realify X Y s r) (m*two) (s*two) (r*two))
      (realify (matMul U X m s r) (matMul U Y m s r) m r) (m*two) (r*two) :=
  matEq_trans (matMul_add_right _ _ _ _ _ _) (matAdd_congr_matEq (product_id_right _ _ _ _ _ _)
    (matEq_trans (matMul_matKron _ _ _ _ _ _ _ _ _ _)
      (matKron_congr_matEq (matEq_refl _ _ _) (matMul_id_left J two two))))

private theorem imaginary_action (U X Y m s r : PTm n) :
    let I := identityMat (two : PTm n)
    let K := rectMetricAdjoint I I J two two
    Γ ⊢[PRAAx] matEq (matMul (matKron U K m s two two) (realify X Y s r) (m*two) (s*two) (r*two))
      (matAdd (matKron (matMul U Y m s r) I m r two two)
        (matNeg (matKron (matMul U X m s r) J m r two two) (m*two) (r*two)) (m*two) (r*two))
      (m*two) (r*two) := by
  intro I K
  refine matEq_trans (matMul_add_right _ _ _ _ _ _) (matEq_trans (matAdd_comm _ _ _ _) ?_)
  refine matAdd_congr_matEq (matEq_trans (matMul_matKron _ _ _ _ _ _ _ _ _ _)
    (matKron_congr_matEq (matEq_refl _ _ _) adjoint_mul_J)) ?_
  exact matEq_trans (matMul_matKron _ _ _ _ _ _ _ _ _ _) (matEq_trans
    (matKron_congr_matEq (matEq_refl _ _ _) (matEq_trans (matMul_id_right K two two) adjoint_J))
    (matKron_neg_right _ _ _ _ _ _))

theorem adjoint_product (G X Y V W m r : PTm n) {H s : PTm n}
    (hs : Γ ⊢[PRAAx] symmetric H s) (hp : Γ ⊢[PRAAx] positivePivots H s) :
    let I := identityMat (two : PTm n)
    let A := rectMetricAdjoint (matKron G I m m two two) (matKron H I s s two two)
      (realify X Y m s) (m*two) (s*two)
    Γ ⊢[PRAAx] matEq (matMul A (realify V W m r) (s*two) (m*two) (r*two))
      (realify (realPart G H X Y V W m s r) (imagPart G H X Y V W m s r) s r) (s*two) (r*two) := by
  intro I A
  have hn := symmetric_positive_nonzero H s hs hp
  have nz := symmetric_positive_nonzero (Γ := Γ) I two (sym two) (pivots two)
  have a := matEq_trans (rectMetricAdjoint_matKron G I H I X I m s two two hn nz)
    (matKron_congr_matEq (matEq_refl _ _ _)
      (matEq_trans (adjoint_id_metric I two two) (transpose_identityMat two)))
  have b := rectMetricAdjoint_matKron G I H I Y J m s two two hn nz
  have e := matEq_trans (rectMetricAdjoint_add _ _ _ _ _ _) (matAdd_congr_matEq a b)
  refine matEq_trans (matMul_congr_left _ _ _ _ e) (matEq_trans (matMul_add_left _ _ _ _ _ _) ?_)
  refine matEq_trans (matAdd_congr_matEq (real_action _ _ _ _ _ _) (imaginary_action _ _ _ _ _ _)) ?_
  exact matEq_trans (shuffle _ _ _ _ _ _) (matEq_symm (matAdd_congr_matEq
    (matKron_add_left _ _ _ _ _ _ _) (matKron_sub_left _ _ _ _ _ _ _)))

theorem hsInner_realify (G X Y V W m : PTm n) {H s : PTm n}
    (hs : Γ ⊢[PRAAx] symmetric H s) (hp : Γ ⊢[PRAAx] positivePivots H s) :
    let I := identityMat (two : PTm n)
    Γ ⊢[PRAAx] hsInner (matKron G I m m two two) (matKron H I s s two two)
      (realify X Y m s) (realify V W m s) (m*two) (s*two) ≐
      multiply (natCode two) (add (hsInner G H X V m s) (hsInner G H Y W m s)) :=
  (matTrace_congr_matEq (adjoint_product G X Y V W m s hs hp)).eqTrans
    ((trace_realify _ _ _).eqTrans (multiply_congr (.eqRefl _) (matTrace_add _ _ _)))

theorem hsNormSq_realify (G X Y m : PTm n) {H s : PTm n}
    (hs : Γ ⊢[PRAAx] symmetric H s) (hp : Γ ⊢[PRAAx] positivePivots H s) :
    let I := identityMat (two : PTm n)
    Γ ⊢[PRAAx] hsNormSq (matKron G I m m two two) (matKron H I s s two two)
      (realify X Y m s) (m*two) (s*two) ≐
      multiply (natCode two) (add (hsNormSq G H X m s) (hsNormSq G H Y m s)) :=
  hsInner_realify G X Y X Y m hs hp

#print axioms real_action
#print axioms adjoint_product
#print axioms hsNormSq_realify

end LeanProofs.IPRA.Analysis.RationalRealification
