import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalApproximateRows

/-! # Distortion from the defect of a rational rotation

The loss in squared norm from left multiplication by V is
the pairing with (I − V*V)A. Its positive part bounds the
distortion without requiring exact orthogonality of V. -/

set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 21000

namespace LeanProofs.IPRA.Analysis.RationalMatrixFamilies

open_ipra
open GaussianRationalSyntheticBounds (natCode subst_natCode add_monotone)
open RationalAlgebra (add_commutative add_congr multiply_congr)
open RationalArgmin (rationalLE rationalLE_congr reflexive subst_rationalLE)
open RationalArithmetic (add multiply maximum maximum_bounds subst_add subst_multiply subst_maximum)
open RationalDivision (add_zero_right rationalEq_of_eq rationalEq_trans rationalEq_recode)
open RationalGreedySubspaceSelection (translateBlockBody inst2_translateBlockBody
  greedy199Param subst_greedy199Param)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matSub subst_matSub matAdd_sub_cancel matTrace_congr_matEq)
open RationalMetricTraceInequalities (hsNormSq subst_hsNormSq hsInner subst_hsInner hsInner_add_right
  hsInner_congr_matEq hsNormSq_congr_matEq rectMetricAdjoint subst_rectMetricAdjoint rectMetricAdjoint_mul)
open RationalOrthogonalBasis (rationalLE_of_rationalEq_left)
open RationalPrimeValuation (nonzero subst_nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant subst_determinant)
open private double from IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalSquaredDefect

variable {n : ℕ} {Γ : List (Fm PTm n)} {G m : PTm n}

def rotationLoss (G H A V m s : PTm n) :=
  let P := matMul (rectMetricAdjoint G G V m m) (matMul V A m m s) m m s
  hsInner G H A (matSub A P m s) m s

ipra_subst rotationLoss [subst_hsInner,subst_matSub,subst_matMul,subst_rectMetricAdjoint]

theorem rotation_identity (H A V s : PTm n) (gn : Γ ⊢[PRAAx] nonzero (determinant G m)) :
    Γ ⊢[PRAAx] hsNormSq G H A m s ≐ add (hsNormSq G H (matMul V A m m s) m s)
      (rotationLoss G H A V m s) := by
  let T := matMul V A m m s
  let P := matMul (rectMetricAdjoint G G V m m) T m m s
  have pull : Γ ⊢[PRAAx] hsNormSq G H T m s ≐ hsInner G H A P m s :=
    matTrace_congr_matEq (matEq_trans
      (matMul_congr_left T s m s (rectMetricAdjoint_mul G G H V A m m s gn))
      (matMul_assoc _ _ _ _ _ _ _))
  refine (hsInner_congr_matEq (matEq_refl _ _ _) (matEq_symm (matAdd_sub_cancel A P m s))).eqTrans ?_
  exact (hsInner_add_right _ _ _ _ _ _ _).eqTrans
    ((add_commutative _ _).eqTrans (add_congr pull.eqSymm (.eqRefl _)))

private theorem positive_part (x : PTm n) :
    Γ ⊢[PRAAx] rationalLE x (multiply (natCode two) (maximum (natCode zero) x)) := by
  have h := maximum_bounds (Γ := Γ) (natCode zero) x
  refine rationalLE_of_rationalEq_left (rationalEq_trans (rationalEq_of_eq (add_zero_right x))
    (rationalEq_recode _)) ?_
  exact rationalLE_congr (.eqRefl _) (double _).eqSymm (add_monotone _ _ _ _ h.andE₂ h.andE₁)

def charge (V : PTm 2) : PTm 2 :=
  let g := fstT (fstT (var 1))
  let A := sndT (fstT (var 1))
  let s := fstT (fstT (sndT (var 1)))
  let v := sndT (sndT (var 1))
  maximum (natCode zero) (rotationLoss (fstT g) (sndT g) A (inst2 V (var 0) v) s s)

theorem charge_at (V : PTm 2) (G H A s v i : PTm n) :
    Γ ⊢[PRAAx] inst2 (charge V) i (greedy199Param G H A s s v) ≐
      maximum (natCode zero) (rotationLoss G H A (inst2 V i v) s s) := by
  change Γ ⊢[PRAAx] Syn.subst ![i,greedy199Param G H A s s v] (charge V) ≐ _
  simp only [charge,subst_maximum,subst_natCode,subst_rotationLoss,subst_inst2,subst_fstT,subst_sndT,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one,ConciseIPRA.PTm.subst_zero]
  ipra_pair_simp using [greedy199Param,subst_maximum,subst_rotationLoss,subst_inst2]

theorem charge_distorted (V : PTm 2) (H A J v : PTm n)
    (gn : Γ ⊢[PRAAx] nonzero (determinant G m)) :
    let z := greedy199Param G H A m m v
    Γ ⊢[PRAAx] distorted (translateBlockBody V) (charge V) G H A m J z z := by
  dsimp only [distorted]
  ipra_enter [_hi] with [gn] using [subst_nonzero,subst_determinant,subst_rationalLE,subst_hsNormSq,
    subst_add,subst_multiply,subst_natCode,subst_inst2,subst_greedy199Param]
  ipra_scope i sh Δ shifting [G,H,A,m,v]
  have eq := inst2_translateBlockBody (Γ := Δ) V i G' H' A' m' m' v'
  have e := hsNormSq_congr_matEq (G₁ := G') (G₂ := H') (matEq_of_eq (M := m') (N := m') eq)
  have t := charge_at (Γ := Δ) V G' H' A' m' v' i
  exact rationalLE_congr (rotation_identity H' A' (inst2 V i v') m' gn).eqSymm
    (add_congr e.eqSymm (multiply_congr (.eqRefl _) t.eqSymm))
    (add_monotone _ _ _ _ (reflexive _) (positive_part _))

#print axioms rotation_identity
#print axioms charge_distorted

end LeanProofs.IPRA.Analysis.RationalMatrixFamilies
