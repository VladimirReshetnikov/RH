import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianMomentApproximation
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalInnerYoung

/-! # Weighted approximation of Gaussian second moments

Keep the leading coefficient as close to one as needed by choosing
the weight on the squared error. The estimate holds before summing
and for families with distinct parameter codes. -/

set_option autoImplicit false
set_option maxHeartbeats 1050000
set_option maxRecDepth 23000

namespace LeanProofs.IPRA.Analysis.GaussianMatrixEnergy

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open GaussianRationalSyntheticBounds (natCode subst_natCode)
open RationalAlgebra (multiply_congr multiply_add add_congr)
open RationalArgmin (rationalLE rationalLE_congr subst_rationalLE)
open RationalArithmetic (multiply add)
open RationalEnergyComparison (cancel_scale)
open RationalFiniteSum (sum_monotone termwiseLE subst_term)
open RationalIdentityMetric (sym pivots)
open RationalMatrixAlgebra (identityMat matEq_refl)
open RationalProjectedEnergy (hs_young)
open RationalNaturalProducts (multiply_interchange)
open RationalSumAdditivity (addedBody added_term sum_additive)
open RationalSumLinearity (scaledBody scaled_term sum_homogeneous)
open SpreadCodedMatrixAlgebra (matSub subst_matSub)

variable {n : ℕ} {Γ : List (Fm PTm n)}


theorem total_young (X Y s t : PTm n) :
    Γ ⊢[PRAAx] rationalLE (multiply (natCode t) (total X s s))
      (add (multiply (natCode (t+one)) (total Y s s))
        (multiply (natCode (t*(t+one))) (total (matSub X Y s s) s s))) := by
  let k := s*two
  have h := matEq_refl (Γ := Γ) (identityMat k) k k
  have a := norm_eq_total h (matEq_refl _ _ _) (coordinates X s s)
  have b := norm_eq_total h (matEq_refl _ _ _) (coordinates Y s s)
  have c := norm_eq_total h (realizes_sub (matEq_refl _ _ _) (matEq_refl _ _ _))
    (coordinates (matSub X Y s s) s s)
  apply cancel_scale Common.one_le_two
  exact rationalLE_congr ((multiply_congr (.eqRefl _) a).eqTrans (multiply_interchange _ _ _))
    ((add_congr ((multiply_congr (.eqRefl _) b).eqTrans (multiply_interchange _ _ _))
      ((multiply_congr (.eqRefl _) c).eqTrans (multiply_interchange _ _ _))).eqTrans
        (multiply_add _ _ _).eqSymm)
    (hs_young _ _ t (sym k) (pivots k) (sym k) (pivots k))

theorem secondMoment_young (X Y : PTm 2) (s N x y t : PTm n) :
    let D := differences X Y
    let z := differenceData s x y
    Γ ⊢[PRAAx] rationalLE (multiply (natCode t) (secondMoment X s N x))
      (add (multiply (natCode (t+one)) (secondMoment Y s N y))
        (multiply (natCode (t*(t+one))) (secondMoment D s N z))) := by
  intro D z
  let A := scaledBody (levelEnergy Y)
  let B := scaledBody (levelEnergy D)
  let u := pairT (natCode (t+one)) (pairT s y)
  let v := pairT (natCode (t*(t+one))) (pairT s z)
  refine rationalLE_congr (sum_homogeneous (levelEnergy X) N (natCode t) (pairT s x))
    ((sum_additive A B N u v).eqTrans
      (add_congr (sum_homogeneous _ _ _ _) (sum_homogeneous _ _ _ _))) (sum_monotone _ _ _ _ _ ?_)
  unfold termwiseLE u v z
  ipra_enter [_hi] using [subst_term,subst_rationalLE,subst_natCode,subst_differenceData]
  unfold A B D
  refine rationalLE_congr ((scaled_term _ _ _ _).eqTrans
    (multiply_congr (.eqRefl _) (levelEnergy_at _ _ _ _))).eqSymm
    ((added_term _ _ _ _ _).eqTrans (add_congr
      ((scaled_term _ _ _ _).eqTrans (multiply_congr (.eqRefl _) (levelEnergy_at _ _ _ _)))
      ((scaled_term _ _ _ _).eqTrans
        (multiply_congr (.eqRefl _) (levelEnergy_at _ _ _ _))))).eqSymm ?_
  ipra_rw [differences_at] using [subst_total,RationalArithmetic.subst_add,
    RationalArithmetic.subst_multiply,subst_rationalLE]
  exact total_young _ _ _ _

#print axioms total_young
#print axioms secondMoment_young

end LeanProofs.IPRA.Analysis.GaussianMatrixEnergy
