import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalRotationCharge
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalHilbertSchmidtOperator

/-! # Uniform control of the positive rotation losses

The hypothesis only tests the comparison matrices. No bound on A is
required, and the multiplier does not depend on the dimension. -/

set_option autoImplicit false
set_option maxHeartbeats 1150000
set_option maxRecDepth 19000

namespace LeanProofs.IPRA.Analysis.RationalMatrixFamilies

open_ipra
open GaussianRationalSyntheticBounds (natCode subst_natCode)
open RationalAlgebra (multiply_congr multiply_commutative)
open RationalArgmin (left rationalLE subst_rationalLE rationalLE_congr)
open RationalArithmetic (multiply subst_multiply maximum maximum_left maximum_right)
open RationalDivision (multiply_recode_right multiply_zero_right)
open RationalFiniteSum (sum term sum_monotone termwiseLE subst_term)
open RationalGaussianEmbedding (scalarZero scalarOne subst_scalarOne)
open RationalGreedySubspaceSelection (greedy199Param subst_greedy199Param)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matSub subst_matSub matSub_congr_matEq matMul_sub_left
  matTrace_well_formed)
open RationalMetricTraceInequalities (rectMetricAdjoint subst_rectMetricAdjoint hsInner_congr_matEq
  hsInner_operator_bound hsNormSq hsNormSq_nonneg subst_hsNormSq)
open RationalSumConstants (term_constant sum_constant)
open RationalSumLinearity (scaled_term sum_homogeneous)
open RationalSymmetricFactorization (symmetric positivePivots subst_symmetric subst_positivePivots)

variable {n : ℕ} {Γ : List (Fm PTm n)} {G H V m s c J v i : PTm n} {U : PTm 2}

def isometryDefect (G V m : PTm n) :=
  matSub (identityMat m) (matMul (rectMetricAdjoint G G V m m) V m m m) m m

def uniformDefects (U : PTm 2) (G c m J v : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift J) ⟶
    let a := natCode (Syn.shift c)
    let D := isometryDefect (Syn.shift G) (inst2 U (var 0) (Syn.shift v)) (Syn.shift m)
    rationalLE (multiply (multiply a a) (hsNormSq (Syn.shift G) (Syn.shift G) D
      (Syn.shift m) (Syn.shift m))) scalarOne)

ipra_subst isometryDefect [subst_matSub,subst_identityMat,subst_matMul,subst_rectMetricAdjoint]
ipra_subst uniformDefects [Syn.shift_subst,Syn.subst_shift,subst_rationalLE,subst_multiply,
  subst_natCode,subst_hsNormSq,subst_isometryDefect,subst_inst2,subst_scalarOne]

theorem uniformDefects_at (h : Γ ⊢[PRAAx] uniformDefects U G c m J v)
    (hi : Γ ⊢[PRAAx] lt i J) :
    Γ ⊢[PRAAx] rationalLE (multiply (multiply (natCode c) (natCode c))
      (hsNormSq G G (isometryDefect G (inst2 U i v) m) m m)) scalarOne := by
  ipra_elim h at i with [hi] using [uniformDefects,subst_rationalLE,subst_multiply,subst_natCode,
    subst_hsNormSq,subst_isometryDefect,subst_inst2,subst_scalarOne]

private theorem nonnegative_part {d x y : PTm n} (hy : Γ ⊢[PRAAx] rationalLE scalarZero y)
    (h : Γ ⊢[PRAAx] rationalLE (multiply d x) y) :
    Γ ⊢[PRAAx] rationalLE (multiply d (maximum (natCode zero) x)) y := by
  refine .orE (lt_or_le (left x scalarZero) (left scalarZero x)) ?_ ?_
  · exact rationalLE_congr (Prf.eqSymm ((multiply_congr (.eqRefl d)
      (maximum_left scalarZero x .hyp0)).eqTrans
        ((multiply_recode_right _ _).eqTrans (multiply_zero_right d)))) (.eqRefl _) hy.wk
  · exact rationalLE_congr (Prf.eqSymm ((multiply_congr (.eqRefl d)
      (maximum_right scalarZero x .hyp0)).eqTrans (multiply_recode_right _ _))) (.eqRefl _) h.wk

theorem rotationLoss_bound (A : PTm n) (gs : Γ ⊢[PRAAx] symmetric G m)
    (gp : Γ ⊢[PRAAx] positivePivots G m) (hs : Γ ⊢[PRAAx] symmetric H s)
    (hp : Γ ⊢[PRAAx] positivePivots H s)
    (bound : Γ ⊢[PRAAx] rationalLE (multiply (multiply c c)
      (hsNormSq G G (isometryDefect G V m) m m)) scalarOne) :
    Γ ⊢[PRAAx] rationalLE (multiply c (rotationLoss G H A V m s)) (hsNormSq G H A m s) := by
  have h := hsInner_operator_bound A gs gp hs hp bound
  refine rationalLE_congr (multiply_congr (.eqRefl _) (hsInner_congr_matEq (matEq_refl _ _ _) ?_))
    (.eqRefl _) h
  exact matEq_trans (matMul_sub_left _ _ _ _ _ _)
    (matSub_congr_matEq (matMul_id_left _ _ _) (matMul_assoc _ _ _ _ _ _ _))

theorem charge_bound (A : PTm n) (gs : Γ ⊢[PRAAx] symmetric G s)
    (gp : Γ ⊢[PRAAx] positivePivots G s) (hs : Γ ⊢[PRAAx] symmetric H s)
    (hp : Γ ⊢[PRAAx] positivePivots H s)
    (bound : Γ ⊢[PRAAx] uniformDefects U G c s J v) :
    Γ ⊢[PRAAx] rationalLE (multiply (natCode c) (sum (charge U) J (greedy199Param G H A s s v)))
      (multiply (natCode J) (hsNormSq G H A s s)) := by
  have left := sum_homogeneous (Γ := Γ) (charge U) J (natCode c) (greedy199Param G H A s s v)
  have right := (sum_constant (Γ := Γ) J (hsNormSq G H A s s)
    (matTrace_well_formed _ _)).eqTrans (multiply_commutative _ _)
  refine rationalLE_congr left right (sum_monotone _ _ _ _ _ ?_)
  unfold termwiseLE
  ipra_enter [hi] with [gs,gp,hs,hp,bound] using [subst_term,subst_rationalLE,subst_natCode,
    subst_hsNormSq,subst_greedy199Param,subst_symmetric,subst_positivePivots,subst_uniformDefects]
  rw [term_constant]
  refine rationalLE_congr (Prf.eqSymm ((scaled_term _ _ _ _).eqTrans
    (multiply_congr (.eqRefl _) (charge_at _ _ _ _ _ _ _)))) (.eqRefl _) ?_
  exact nonnegative_part (hsNormSq_nonneg _ _ _ _ _ gs gp hs hp)
    (rotationLoss_bound _ gs gp hs hp (uniformDefects_at bound hi))

#print axioms rotationLoss_bound
#print axioms charge_bound

end LeanProofs.IPRA.Analysis.RationalMatrixFamilies
