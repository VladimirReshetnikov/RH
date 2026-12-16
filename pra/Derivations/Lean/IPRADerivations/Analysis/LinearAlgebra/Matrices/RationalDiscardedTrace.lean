import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalRetainedEnergy
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalTraceError

/-! # Controlling the discarded energy by comparison with a model operator -/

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

open RationalBlockTriangular (matAdd)
open RationalMatrixTraceAndProjectors (matTrace_add)
open RationalAlgebra (multiply_add)
open GaussianRationalSyntheticBounds (natCode_add)

def smallTrace (B s b : PTm n) :=
  rationalLE (multiply (natCode (pw b (num 4))) (matTrace B s)) (natCode s)

ipra_subst smallTrace [subst_rationalLE,subst_multiply,subst_natCode,subst_matTrace,subst_ap2]

theorem trace_comparison {H M B E s b : PTm n}
    (hs : Γ ⊢[PRAAx] symmetric H s) (hp : Γ ⊢[PRAAx] positivePivots H s)
    (hb : Γ ⊢[PRAAx] le one b)
    (eq : Γ ⊢[PRAAx] matEq M (matAdd E B s s) s s)
    (model : Γ ⊢[PRAAx] smallTrace B s b) (err : Γ ⊢[PRAAx] smallError H E s b) :
    Γ ⊢[PRAAx] rationalLE (multiply (natCode (pw b (num 4))) (matTrace M s)) (natCode (two*s)) := by
  have tr := (matTrace_congr_matEq eq).eqTrans (matTrace_add E B s)
  have twice : Γ ⊢[PRAAx] s+s ≐ two*s := by apply deriveNat; ipra_simps; ring
  exact rationalLE_congr
    ((multiply_congr (.eqRefl _) tr).eqTrans (multiply_add _ _ _)).eqSymm
    ((natCode_add _ _).eqTrans (natCode_congr twice))
    (add_monotone _ _ _ _ (trace_error hs hp hb err) model)

def lostGram (G H P A m s : PTm n) :=
  gramOp G H (matMul (matSub (identityMat m) P m m) A m m s) m s

ipra_subst lostGram [subst_gramOp,subst_matMul,subst_matSub,subst_identityMat]

theorem discarded_of_model {G H P A B m s b : PTm n}
    (hs : Γ ⊢[PRAAx] symmetric H s) (hp : Γ ⊢[PRAAx] positivePivots H s)
    (hb : Γ ⊢[PRAAx] le one b)
    (model : Γ ⊢[PRAAx] smallTrace B s b)
    (err : Γ ⊢[PRAAx] smallError H (matSub (lostGram G H P A m s) B s s) s b) :
    Γ ⊢[PRAAx] discardedBound G H P A m s (pw b (num 4)) (two*s) :=
  trace_comparison hs hp hb (matEq_symm (matAdd_sub_cancel _ _ _ _)) model err

#print axioms discarded_of_model

end LeanProofs.IPRA.Analysis.RationalProjectedEnergy
