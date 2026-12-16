import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMetricTraceInequalities
import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.RationalScaledUpper

/-! # An upper bound for the Hilbert–Schmidt pairing

If X has no more squared mass than Y then ⟨Y,X⟩ ≤ ⟨Y,Y⟩.
Use positivity on Y − X to avoid extracting a square root. -/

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

theorem twice_inner {G H X Y m s : PTm n}
    (gs : Γ ⊢[PRAAx] symmetric G m) (gp : Γ ⊢[PRAAx] positivePivots G m)
    (hs : Γ ⊢[PRAAx] symmetric H s) (hp : Γ ⊢[PRAAx] positivePivots H s) :
    Γ ⊢[PRAAx] rationalLE
      (RationalArithmetic.add (hsInner G H Y X m s) (hsInner G H Y X m s))
      (RationalArithmetic.add (hsNormSq G H Y m s) (hsNormSq G H X m s)) := by
  let D := matSub Y X m s
  let B (U V : PTm n) := hsInner G H U V m s
  have eq := matAdd_sub_cancel (Γ := Γ) Y X m s
  have left (U : PTm n) : Γ ⊢[PRAAx] RationalArithmetic.add (B D U) (B X U) ≐ B Y U :=
    (hsInner_add_left G H D X U m s).eqSymm.eqTrans (hsInner_congr_matEq eq (matEq_refl U m s))
  have right := (hsInner_add_right (Γ := Γ) G H D D X m s).eqSymm.eqTrans
    (hsInner_congr_matEq (matEq_refl D m s) eq)
  have start := eq_le (rationalEq_symm (rationalEq_trans
    (rationalEq_of_eq (add_zero_left (Γ := Γ) (B D X))) (rationalEq_recode _)))
  have pos := hsNormSq_nonneg G H D m s gs gp hs hp
  have dx := transitive start (rationalLE_congr (.eqRefl _) right
    (add_monotone _ _ _ _ pos (reflexive _)))
  have sym := hsInner_symm G H X Y m s gs hs (symmetric_positive_nonzero H s hs hp)
  have pair := rationalLE_congr (add_congr (.eqRefl _) sym) (left Y)
    (add_monotone _ _ _ _ dx (reflexive _))
  have sum := (add_congr (add_commutative _ (B Y X)) (.eqRefl (B X X))).eqTrans
    ((add_associative _ _ _).eqTrans (add_congr (.eqRefl _) (left X)))
  exact rationalLE_congr sum (.eqRefl _) (add_monotone _ _ _ _ pair (reflexive _))

theorem inner_bound {G H X Y m s : PTm n}
    (gs : Γ ⊢[PRAAx] symmetric G m) (gp : Γ ⊢[PRAAx] positivePivots G m)
    (hs : Γ ⊢[PRAAx] symmetric H s) (hp : Γ ⊢[PRAAx] positivePivots H s)
    (h : Γ ⊢[PRAAx] rationalLE (hsNormSq G H X m s) (hsNormSq G H Y m s)) :
    Γ ⊢[PRAAx] rationalLE (hsInner G H Y X m s) (hsNormSq G H Y m s) := by
  exact cancel_double (transitive (twice_inner gs gp hs hp)
    (add_monotone _ _ _ _ (reflexive _) h))

#print axioms twice_inner

#print axioms inner_bound

end LeanProofs.IPRA.Analysis.RationalProjectedEnergy
