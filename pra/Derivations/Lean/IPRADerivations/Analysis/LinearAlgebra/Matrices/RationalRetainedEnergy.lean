import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalProjectedSelection
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalReflectedGram
import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.RationalScaledLower

/-! # Retained energy on every projected source subspace

The squared Gram error controls the source before projecting in the
target. A bound for the discarded part on the whole source then
suffices for every source projector. -/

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

open RationalMetricTraceInequalities (selfAdjoint_mul_adjoint_left rectMetricAdjoint_mul
  hsNormSq_congr_matEq hsNormSq_left_projector_le)
open RationalMatrixTraceAndProjectors (metricAdjoint_eq_of_self_adjoint)
open private hsNormSq_right_projector_trace_eq from
  IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMetricTraceInequalities
open RationalMetricTraceInequalities (hsNormSq hsNormSq_left_pythagoras hsNormSq_right_projector_le
  selfAdjoint_sub selfAdjoint_add)
open RationalArgmin (eq_le)
open RationalDivision (rationalEq_of_eq subtract_congr)
open GaussianRationalSyntheticBounds (natCode_congr)
open RationalAlgebra (multiply_congr add_congr)
open RationalEnergyComparison (complement_bound relax_lower split_lower)

def discardedBound (G H P A m s c u : PTm n) :=
  rationalLE (multiply (natCode c)
    (hsNormSq G H (matMul (matSub (identityMat m) P m m) A m m s) m s)) (natCode u)

theorem gram_lower {G H A Q m s a b : PTm n}
    (gs : Γ ⊢[PRAAx] symmetric G m)
    (hs : Γ ⊢[PRAAx] symmetric H s) (hp : Γ ⊢[PRAAx] positivePivots H s)
    (hq : Γ ⊢[PRAAx] orthProjector H Q s) (tr : Γ ⊢[PRAAx] matTrace Q s ≐ natCode a)
    (size : Γ ⊢[PRAAx] le a s) (hb : Γ ⊢[PRAAx] le one b)
    (near : Γ ⊢[PRAAx] nearIdentity (gramOp G H A m s) s b) :
    let c := pw b (num 4)
    Γ ⊢[PRAAx] rationalLE (natCode (c*a)) (RationalArithmetic.add (natCode s)
      (multiply (natCode c) (hsNormSq G H (matMul A Q m s s) m s))) := by
  intro c
  let B := gramOp G H A m s
  have hn := symmetric_positive_nonzero H s hs hp
  have sa := selfAdjoint_mul_adjoint_left G H A m s gs hs hn
  have id := selfAdjoint_id (Γ := Γ) H s
  have budget := budget_of_near hs hp (selfAdjoint_add id (selfAdjoint_sub id sa)) hb (reflected_near near)
  have upper := energy_at budget size hq (eq_le (rationalEq_of_eq tr))
  have eq := hsNormSq_right_projector_trace_eq G H A Q m s hn hq
  have pair := (add_congr (.eqRefl _) eq).eqTrans
    ((reflected_trace B Q s).eqTrans (add_congr tr tr))
  exact relax_lower (pw_one_le hb (num 6)) (pw_le_pw_exp hb (by ipra_le!)) (complement_bound pair upper)

theorem retained_of_discarded {G H P A Q m s a b : PTm n}
    (gs : Γ ⊢[PRAAx] symmetric G m) (gp : Γ ⊢[PRAAx] positivePivots G m)
    (hs : Γ ⊢[PRAAx] symmetric H s) (hp : Γ ⊢[PRAAx] positivePivots H s)
    (pr : Γ ⊢[PRAAx] orthProjector G P m) (hq : Γ ⊢[PRAAx] orthProjector H Q s)
    (tr : Γ ⊢[PRAAx] matTrace Q s ≐ natCode a)
    (size : Γ ⊢[PRAAx] le a s) (hb : Γ ⊢[PRAAx] le one b)
    (near : Γ ⊢[PRAAx] nearIdentity (gramOp G H A m s) s b)
    (bad : Γ ⊢[PRAAx] discardedBound G H P A m s (pw b (num 4)) (num 4*s)) :
    Γ ⊢[PRAAx] retainedEnergy G H (matMul P (matMul A Q m s s) m m s) m s a b := by
  let D := matSub (identityMat m) P m m
  have low := gram_lower gs hs hp hq tr size hb near
  have split := hsNormSq_left_pythagoras G H P (matMul A Q m s s) m s pr
  have hi := hsNormSq_right_projector_le G H Q (matMul D A m m s) m s gs gp hs hp hq
  have eq := hsNormSq_congr_matEq (G₁ := G) (G₂ := H) (matMul_assoc (Γ := Γ) D A Q m m s s)
  have cost := transitive (multiply_monotone _ _ _ (natCode_nonnegative _)
    (rationalLE_congr eq (.eqRefl _) hi)) bad
  exact rationalLE_congr (subtract_congr (.eqRefl _) (natCode_congr (by ipra_ring))) (.eqRefl _)
    (split_lower low split cost)

#print axioms gram_lower
#print axioms retained_of_discarded

end LeanProofs.IPRA.Analysis.RationalProjectedEnergy
