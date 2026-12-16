import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalNearIdentityMass
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalOrbitWeights

/-! # The overlap with an isometric translate is largest at the identity -/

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

open RationalMetricTraceInequalities (rectMetricAdjoint_mul rectMetricAdjoint_invol isMetricIsometry)
open RationalMatrixTraceAndProjectors (matTrace_congr_matEq)
open RationalArgmin (reflexive transitive)

theorem energy_inner (X Y : PTm n) {G H m s : PTm n}
    (gs : Γ ⊢[PRAAx] symmetric G m) (gp : Γ ⊢[PRAAx] positivePivots G m)
    (hs : Γ ⊢[PRAAx] symmetric H s) (hp : Γ ⊢[PRAAx] positivePivots H s) :
    Γ ⊢[PRAAx] hsInner G G (energy G H X m s) (energy G H Y m s) m m ≐ overlap G H X Y m s := by
  let D := rectMetricAdjoint G H X m s
  have gn := symmetric_positive_nonzero G m gs gp
  have hn := symmetric_positive_nonzero H s hs hp
  have adj := matEq_trans (rectMetricAdjoint_mul G H G X D m s m hn)
    (matMul_congr_left D m s m (rectMetricAdjoint_invol G H X m s gs gn hs hn))
  exact matTrace_congr_matEq (matMul_congr_left _ m m m adj)

theorem overlap_peak (A : PTm n) {G H V m s : PTm n}
    (gs : Γ ⊢[PRAAx] symmetric G m) (gp : Γ ⊢[PRAAx] positivePivots G m)
    (hs : Γ ⊢[PRAAx] symmetric H s) (hp : Γ ⊢[PRAAx] positivePivots H s)
    (iso : Γ ⊢[PRAAx] isMetricIsometry G V m) :
    Γ ⊢[PRAAx] rationalLE (overlap G H A (matMul V A m m s) m s) (overlap G H A A m s) := by
  let W := matMul V A m m s
  have e := energy_inner A A gs gp hs hp
  have f := (energy_inner W W gs gp hs hp).eqTrans (common_translate A A gs gp hs hp iso)
  have le := rationalLE_congr f.eqSymm e.eqSymm (reflexive _)
  exact rationalLE_congr (energy_inner A W gs gp hs hp) e (inner_bound gs gp gs gp le)

theorem orbit_peak (U : PTm 2) (y i : PTm n) {G H A m s b : PTm n}
    (gs : Γ ⊢[PRAAx] symmetric G m) (gp : Γ ⊢[PRAAx] positivePivots G m)
    (hs : Γ ⊢[PRAAx] symmetric H s) (hp : Γ ⊢[PRAAx] positivePivots H s)
    (iso : Γ ⊢[PRAAx] isMetricIsometry G (inst2 U i y) m)
    (hb : Γ ⊢[PRAAx] le (num 3) b) (near : Γ ⊢[PRAAx] nearIdentity (gramOp G H A m s) s b) :
    Γ ⊢[PRAAx] rationalLE (inst2 (orbitTerm U) i (orbitData G H A m s y)) (natCode (two*s)) := by
  have sa := selfAdjoint_mul_adjoint_left G H A m s gs hs (symmetric_positive_nonzero H s hs hp)
  have e := (overlap_eq A _ gs gp hs hp).eqTrans (orbit_term U A y i gs gp hs hp).eqSymm
  have le := rationalLE_congr e (overlap_eq A A gs gp hs hp) (overlap_peak A gs gp hs hp iso)
  exact transitive le (near_mass hs hp sa hb near)

#print axioms orbit_peak

open RationalClearedSums (weights clears_at cleared)
open RationalFiniteSum (denominator)
open RationalOrthogonalBasis (le_of_natCode_le rationalLE_of_rationalEq)
open RationalDivision (rationalEq_refl)
open RationalArithmetic (multiply_monotone)
open GaussianRationalSyntheticBounds (natCode_nonnegative natCode_multiply)

theorem weight_peak (U : PTm 2) (y : PTm n) {G H A N m s b i : PTm n}
    (gs : Γ ⊢[PRAAx] symmetric G m) (gp : Γ ⊢[PRAAx] positivePivots G m)
    (hs : Γ ⊢[PRAAx] symmetric H s) (hp : Γ ⊢[PRAAx] positivePivots H s)
    (hi : Γ ⊢[PRAAx] lt i N)
    (iso : Γ ⊢[PRAAx] isMetricIsometry G (inst2 U i y) m)
    (hb : Γ ⊢[PRAAx] le (num 3) b) (near : Γ ⊢[PRAAx] nearIdentity (gramOp G H A m s) s b) :
    Γ ⊢[PRAAx] le (inst2 (weights (orbitTerm U)) i (weightData U G H A N m s y))
      (denominator (orbitTerm U) N (orbitData G H A m s y)*(two*s)) := by
  have h := cleared _ _ _ (orbit_nonnegative U A N y gs gp hs hp)
  have e := clears_at h hi
  have peak := orbit_peak U y i gs gp hs hp iso hb near
  apply le_of_natCode_le
  exact rationalLE_of_rationalEq e (RationalDivision.rationalEq_of_eq (natCode_multiply _ _))
    (multiply_monotone _ _ _ (natCode_nonnegative _) peak)

#print axioms weight_peak

end LeanProofs.IPRA.Analysis.RationalProjectedEnergy
