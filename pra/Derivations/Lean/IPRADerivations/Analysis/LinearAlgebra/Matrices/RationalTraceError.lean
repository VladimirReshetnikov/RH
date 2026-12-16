import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalInnerBound

/-! # A trace estimate for arbitrary errors in a positive rational metric -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 6400

namespace LeanProofs.IPRA.Analysis.RationalProjectedEnergy

open_ipra
open GaussianRationalSyntheticBounds (natCode subst_natCode natCode_nonnegative)
open RationalArgmin (rationalLE subst_rationalLE rationalLE_congr transitive)
open RationalArithmetic (multiply subst_multiply multiply_monotone)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matTrace matSub subst_matSub subst_matTrace matTrace_congr_matEq)
open RationalSymmetricFactorization (symmetric positivePivots subst_symmetric subst_positivePivots
  symmetric_positive_nonzero)
open RationalMetricTraceInequalities (orthProjector subst_orthProjector selfAdjoint subst_selfAdjoint
  selfAdjoint_id rectMetricAdjoint subst_rectMetricAdjoint matrix_greedy_energy_upper)

variable {n : ℕ} {Γ : List (Fm PTm n)}

open RationalMetricTraceInequalities (hsInner hsNormSq hsInner_symm hsNormSq_nonneg
  hsInner_congr_matEq hsInner_add_left hsInner_add_right hsInner_scale_left hsInner_scale_right)
open RationalMatrixTraceAndProjectors (matTrace_id matAdd_sub_cancel metricAdjoint_eq_of_self_adjoint)
open RationalLocalInversion (scaleMat)
open RationalArgmin (reflexive eq_le)
open RationalAlgebra (add_congr add_associative add_commutative multiply_congr multiply_associative)
open RationalDivision (add_zero_left rationalEq_symm rationalEq_recode rationalEq_of_eq rationalEq_trans)
open GaussianRationalSyntheticBounds (add_monotone natCode_multiply natCode_congr)
open RationalEnergyComparison (cancel_double relax_upper)

theorem identity_pairing (A : PTm n) {H s : PTm n}
    (hs : Γ ⊢[PRAAx] symmetric H s) (hp : Γ ⊢[PRAAx] positivePivots H s) :
    Γ ⊢[PRAAx] hsInner H H (identityMat s) A s s ≐ matTrace A s := by
  have nz := symmetric_positive_nonzero H s hs hp
  have e := metricAdjoint_eq_of_self_adjoint H _ s nz (selfAdjoint_id H s)
  exact matTrace_congr_matEq (matEq_trans (matMul_congr_left A s s s e) (matMul_id_left A s s))

theorem scaled_trace {H E s d : PTm n}
    (hs : Γ ⊢[PRAAx] symmetric H s) (hp : Γ ⊢[PRAAx] positivePivots H s)
    (h : Γ ⊢[PRAAx] rationalLE (multiply (natCode (d*d)) (hsNormSq H H E s s)) (natCode s)) :
    Γ ⊢[PRAAx] rationalLE (multiply (natCode d) (matTrace E s)) (natCode s) := by
  let I := identityMat s
  let D := natCode d
  let X := scaleMat D E s s
  have norm : Γ ⊢[PRAAx] hsNormSq H H X s s ≐ multiply (natCode (d*d)) (hsNormSq H H E s s) :=
    (hsInner_scale_left H H D E X s s).eqTrans
      ((multiply_congr (.eqRefl D) (hsInner_scale_right H H D E E s s)).eqTrans
        ((multiply_associative _ _ _).eqSymm.eqTrans (multiply_congr (natCode_multiply d d) (.eqRefl _))))
  have id : Γ ⊢[PRAAx] hsNormSq H H I s s ≐ natCode s :=
    (identity_pairing I hs hp).eqTrans (matTrace_id s)
  have pair := inner_bound hs hp hs hp (rationalLE_congr norm.eqSymm id.eqSymm h)
  exact rationalLE_congr ((hsInner_scale_right _ _ _ _ _ _ _).eqTrans
    (multiply_congr (.eqRefl _) (identity_pairing E hs hp))) id pair

def smallError (H E s b : PTm n) :=
  rationalLE (multiply (natCode (pw b (num 12))) (hsNormSq H H E s s)) (natCode s)

ipra_subst smallError [subst_rationalLE,subst_multiply,subst_natCode,
  RationalMetricTraceInequalities.subst_hsNormSq,subst_ap2]

theorem trace_error {H E s b : PTm n}
    (hs : Γ ⊢[PRAAx] symmetric H s) (hp : Γ ⊢[PRAAx] positivePivots H s)
    (hb : Γ ⊢[PRAAx] le one b) (h : Γ ⊢[PRAAx] smallError H E s b) :
    Γ ⊢[PRAAx] rationalLE (multiply (natCode (pw b (num 4))) (matTrace E s)) (natCode s) := by
  have e : Γ ⊢[PRAAx] (num 12 : PTm n) ≐ num 6 + num 6 := by
    apply deriveNat; ipra_simps; norm_num
  have sq := (congrAp2 powF e (.eqRefl b)).eqTrans (pw_add b (num 6) (num 6))
  exact relax_upper (pw_one_le hb (num 6)) (pw_le_pw_exp hb (by ipra_le!))
    (scaled_trace hs hp (rationalLE_congr (multiply_congr (natCode_congr sq) (.eqRefl _)) (.eqRefl _) h))

#print axioms scaled_trace
#print axioms trace_error

end LeanProofs.IPRA.Analysis.RationalProjectedEnergy
