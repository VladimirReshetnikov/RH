import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.RationalThreeErrors
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalRepeatedGram

/-! # Squared norm of an operator close to the identity -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 6400

namespace LeanProofs.IPRA.Analysis.RationalProjectedEnergy

open_ipra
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
open RationalEnergyComparison (three_errors relax_upper)
open RationalMetricTraceInequalities (hsInner hsNormSq hsInner_add_left hsInner_add_right hsInner_symm
  hsInner_congr_matEq)
open RationalMatrixTraceAndProjectors (matTrace matTrace_id matAdd_sub_cancel)
open RationalAlgebra (add_congr)
open RationalArithmetic (add)

theorem mass_expansion (K : PTm n) {H s : PTm n}
    (hs : Γ ⊢[PRAAx] symmetric H s) (hp : Γ ⊢[PRAAx] positivePivots H s) :
    let E := matSub K (identityMat s) s s
    Γ ⊢[PRAAx] hsNormSq H H K s s ≐
      add (add (hsNormSq H H E s s) (matTrace E s)) (add (matTrace E s) (natCode s)) := by
  intro E
  let I := identityMat s
  have e := matAdd_sub_cancel (Γ := Γ) K I s s
  have right (X : PTm n) : Γ ⊢[PRAAx] hsInner H H X K s s ≐
      add (hsInner H H X E s s) (hsInner H H X I s s) :=
    (hsInner_congr_matEq (matEq_refl _ _ _) (matEq_symm e)).eqTrans (hsInner_add_right _ _ _ _ _ _ _)
  have tr := identity_pairing E hs hp
  have sym := hsInner_symm H H E I s s hs hs (symmetric_positive_nonzero H s hs hp)
  refine (hsInner_congr_matEq (matEq_symm e) (matEq_refl _ _ _)).eqTrans ?_
  refine (hsInner_add_left _ _ _ _ _ _ _).eqTrans ?_
  exact add_congr ((right E).eqTrans (add_congr (.eqRefl _) (sym.eqTrans tr)))
    ((right I).eqTrans (add_congr tr ((identity_pairing I hs hp).eqTrans (matTrace_id s))))

theorem near_mass {H K s b : PTm n}
    (hs : Γ ⊢[PRAAx] symmetric H s) (hp : Γ ⊢[PRAAx] positivePivots H s)
    (sa : Γ ⊢[PRAAx] RationalMetricTraceInequalities.selfAdjoint H K s)
    (hb : Γ ⊢[PRAAx] le (num 3) b) (near : Γ ⊢[PRAAx] nearIdentity K s b) :
    Γ ⊢[PRAAx] rationalLE (hsNormSq H H K s s) (natCode (two*s)) := by
  let E := matSub K (identityMat s) s s
  have hb1 := le_trans (by ipra_le! : Γ ⊢[PRAAx] le one (num 3)) hb
  have sym := selfAdjoint_sub sa (selfAdjoint_id H s)
  have eq := matTrace_selfAdjoint_sq_eq_hsNormSq H E s (symmetric_positive_nonzero H s hs hp) sym
  have h : Γ ⊢[PRAAx] smallError H E s b :=
    rationalLE_congr (multiply_congr (.eqRefl _) eq) (.eqRefl _) near
  refine rationalLE_congr (mass_expansion K hs hp).eqSymm (.eqRefl _) ?_
  exact three_errors
    (relax_upper (pw_one_le hb1 (num 12)) (le_trans hb (le_base_pw (by ipra_le!))) h)
    (relax_upper (pw_one_le hb1 (num 4)) (le_trans hb (le_base_pw (by ipra_le!))) (trace_error hs hp hb1 h))

#print axioms near_mass

end LeanProofs.IPRA.Analysis.RationalProjectedEnergy
