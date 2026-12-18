import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalInnerBound
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.NaturalProducts

/-! # Hilbert–Schmidt bounds for a perturbed matrix

The squared discrepancy controls the loss when replacing one
matrix by another. This uses the two metrics directly. -/

set_option autoImplicit false
set_option maxHeartbeats 1050000
set_option maxRecDepth 16000

namespace LeanProofs.IPRA.Analysis.RationalMetricTraceInequalities

open_ipra
open GaussianRationalSyntheticBounds (natCode natCode_congr add_monotone)
open RationalArgmin (rationalLE rationalLE_congr transitive reflexive)
open RationalAlgebra (add_congr add_commutative add_associative add_shuffle multiply_add multiply_congr)
open RationalArithmetic (add multiply)
open RationalDivision (rationalEq_of_eq rationalEq_recode rationalEq_trans add_rationalEq_congr multiply_one_left)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matSub matAdd_sub_cancel)
open RationalNaturalProducts (multiply_split_nat)
open RationalProjectedEnergy (twice_inner)
open RationalSymmetricFactorization (symmetric positivePivots symmetric_positive_nonzero)

variable {n : ℕ} {Γ : List (Fm PTm n)} {G H X Y A m s δ : PTm n}

private theorem double (x : PTm n) :
    Γ ⊢[PRAAx] multiply (natCode two) x ≐ add x x := by
  have e := rationalEq_trans (rationalEq_of_eq (multiply_one_left (Γ := Γ) x)) (rationalEq_recode _)
  refine (multiply_congr (natCode_congr ?_) (.eqRefl _)).eqTrans
    ((multiply_split_nat x one one).eqTrans (add_rationalEq_congr e e))
  ipra_ring

theorem hsNormSq_via_defect (X Y : PTm n)
    (gs : Γ ⊢[PRAAx] symmetric G m) (gp : Γ ⊢[PRAAx] positivePivots G m)
    (hs : Γ ⊢[PRAAx] symmetric H s) (hp : Γ ⊢[PRAAx] positivePivots H s) :
    Γ ⊢[PRAAx] rationalLE (hsNormSq G H Y m s)
      (multiply (natCode two) (add (hsNormSq G H X m s) (hsNormSq G H (matSub Y X m s) m s))) := by
  let D := matSub Y X m s
  let B (U V : PTm n) := hsInner G H U V m s
  have split := matEq_symm (matAdd_sub_cancel (Γ := Γ) Y X m s)
  have sym := hsInner_symm G H X D m s gs hs (symmetric_positive_nonzero H s hs hp)
  have expand : Γ ⊢[PRAAx] hsNormSq G H Y m s ≐
      add (add (B D D) (B X X)) (add (B D X) (B D X)) := by
    refine (hsInner_congr_matEq split split).eqTrans ((hsInner_add_left _ _ _ _ _ _ _).eqTrans ?_)
    refine (add_congr (hsInner_add_right _ _ _ _ _ _ _) (hsInner_add_right _ _ _ _ _ _ _)).eqTrans ?_
    refine (add_congr (.eqRefl _) ((add_congr sym (.eqRefl _)).eqTrans (add_commutative _ _))).eqTrans ?_
    exact add_shuffle _ _ _ _
  have rhs := (multiply_congr (.eqRefl (natCode two)) (add_commutative (Γ := Γ) (B X X) (B D D))).eqTrans
    (double _)
  exact rationalLE_congr expand.eqSymm rhs.eqSymm
    (add_monotone _ _ _ _ (reflexive _) (twice_inner gs gp hs hp))

theorem hsNormSq_via_approximation (X : PTm n)
    (gs : Γ ⊢[PRAAx] symmetric G m) (gp : Γ ⊢[PRAAx] positivePivots G m)
    (hs : Γ ⊢[PRAAx] symmetric H s) (hp : Γ ⊢[PRAAx] positivePivots H s)
    (distortion : Γ ⊢[PRAAx] rationalLE (hsNormSq G H A m s)
      (add (hsNormSq G H Y m s) (multiply (natCode two) δ))) :
    Γ ⊢[PRAAx] rationalLE (hsNormSq G H A m s)
      (multiply (natCode two) (add (hsNormSq G H X m s)
        (add (hsNormSq G H (matSub Y X m s) m s) δ))) := by
  refine transitive distortion ?_
  exact rationalLE_congr (.eqRefl _)
    ((multiply_add _ _ _).eqSymm.eqTrans (multiply_congr (.eqRefl _) (add_associative _ _ _)))
    (add_monotone _ _ _ _ (hsNormSq_via_defect X Y gs gp hs hp) (reflexive _))

#print axioms hsNormSq_via_defect
#print axioms hsNormSq_via_approximation

end LeanProofs.IPRA.Analysis.RationalMetricTraceInequalities
