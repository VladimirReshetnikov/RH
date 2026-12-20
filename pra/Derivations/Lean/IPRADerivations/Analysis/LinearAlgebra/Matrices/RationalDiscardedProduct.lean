import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalRetainedEnergy

/-! # The cost of two successive projections

Split the discarded map along the first projector. One component
is the original loss at that projector. The other is the projection
of the second loss. The inequality does not require commutation. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 6400

namespace LeanProofs.IPRA.Analysis.RationalProjectedEnergy

open_ipra
open GaussianRationalSyntheticBounds (natCode subst_natCode natCode_nonnegative)
open RationalArgmin (rationalLE_congr transitive)
open RationalArithmetic (multiply_monotone)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matTrace matSub subst_matSub subst_matTrace)
open RationalSymmetricFactorization (symmetric positivePivots subst_symmetric subst_positivePivots)
open RationalMetricTraceInequalities (orthProjector subst_orthProjector)

variable {n : ℕ} {Γ : List (Fm PTm n)}

open RationalMetricTraceInequalities (hsNormSq_congr_matEq hsNormSq_left_projector_le)
open private hsNormSq_right_projector_trace_eq from
  IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMetricTraceInequalities
open RationalMetricTraceInequalities (hsNormSq_left_pythagoras)
open GaussianRationalSyntheticBounds (natCode_congr)
open RationalAlgebra (multiply_congr add_congr)
open RationalMatrixTraceAndProjectors (matSub_congr_matEq matMul_sub_left matMul_sub_right matSub_self
  matSub_zero_right)
open RationalBlockTriangular (matMul_zero_pair_left)
open RationalDivision (multiply_rationalEq_congr rationalEq_refl)
open RationalAlgebra (multiply_add)
open GaussianRationalSyntheticBounds (add_monotone natCode_add)

theorem split_product (R : PTm n) {G P m : PTm n}
    (pr : Γ ⊢[PRAAx] orthProjector G P m) :
    let I := identityMat m
    let D := matSub I (matMul P R m m m) m m
    let E := matSub I P m m
    Γ ⊢[PRAAx] matEq (matMul P D m m m) (matMul P (matSub I R m m) m m m) m m ⋏
      matEq (matMul E D m m m) E m m := by
  intro I D E
  have pp := pr.andE₁
  have ppR := matMul_replace_left R m pp
  have kill := matEq_trans (matMul_sub_left I P P m m m)
    (matEq_trans (matSub_congr_matEq (matMul_id_left P m m) pp) (matSub_self P m m))
  refine .andI ?_ ?_
  · exact matEq_trans (matMul_sub_right P I _ m m m)
      (matEq_trans (matSub_congr_matEq (matEq_refl _ m m) ppR) (matEq_symm (matMul_sub_right P I R m m m)))
  · have eq := matMul_zero_pair_left R m kill
    exact matEq_trans (matMul_sub_right E I _ m m m)
      (matEq_trans (matSub_congr_matEq (matMul_id_right E m m) eq) (matSub_zero_right E m m))

theorem discarded_product {G H P R A m s c u v : PTm n}
    (gs : Γ ⊢[PRAAx] symmetric G m) (gp : Γ ⊢[PRAAx] positivePivots G m)
    (hs : Γ ⊢[PRAAx] symmetric H s) (hp : Γ ⊢[PRAAx] positivePivots H s)
    (pr : Γ ⊢[PRAAx] orthProjector G P m)
    (p : Γ ⊢[PRAAx] discardedBound G H P A m s c u)
    (r : Γ ⊢[PRAAx] discardedBound G H R A m s c v) :
    Γ ⊢[PRAAx] discardedBound G H (matMul P R m m m) A m s c (v+u) := by
  let I := identityMat m
  let D := matSub I (matMul P R m m m) m m
  let E := matSub I P m m
  let F := matSub I R m m
  let X := matMul D A m m s
  have halves := split_product R pr
  have left := matEq_trans (matMul_replace_left A s halves.andE₁) (matMul_assoc P F A m m m s)
  have right := matMul_replace_left A s halves.andE₂
  have split := hsNormSq_left_pythagoras G H P X m s pr
  have eq := (multiply_rationalEq_congr (rationalEq_refl (natCode c)) split).eqTrans
    ((multiply_add _ _ _).eqTrans (add_congr
      (multiply_congr (.eqRefl _) (hsNormSq_congr_matEq left))
      (multiply_congr (.eqRefl _) (hsNormSq_congr_matEq right))))
  have bound := hsNormSq_left_projector_le G H P (matMul F A m m s) m s gs gp hs hp pr
  have part := transitive (multiply_monotone _ _ _ (natCode_nonnegative _) bound) r
  exact rationalLE_congr eq.eqSymm (natCode_add v u) (add_monotone _ _ _ _ part p)

#print axioms discarded_product

theorem retained_two {G H P R A Q m s a b : PTm n}
    (gs : Γ ⊢[PRAAx] symmetric G m) (gp : Γ ⊢[PRAAx] positivePivots G m)
    (hs : Γ ⊢[PRAAx] symmetric H s) (hp : Γ ⊢[PRAAx] positivePivots H s)
    (pr : Γ ⊢[PRAAx] orthProjector G P m)
    (prod : Γ ⊢[PRAAx] orthProjector G (matMul P R m m m) m)
    (hq : Γ ⊢[PRAAx] orthProjector H Q s) (tr : Γ ⊢[PRAAx] matTrace Q s ≐ natCode a)
    (size : Γ ⊢[PRAAx] le a s) (hb : Γ ⊢[PRAAx] le one b)
    (near : Γ ⊢[PRAAx] nearIdentity (gramOp G H A m s) s b)
    (p : Γ ⊢[PRAAx] discardedBound G H P A m s (pw b (num 4)) (two*s))
    (r : Γ ⊢[PRAAx] discardedBound G H R A m s (pw b (num 4)) (two*s)) :
    Γ ⊢[PRAAx] retainedEnergy G H (matMul (matMul P R m m m) (matMul A Q m s s) m m s) m s a b :=
  retained_of_discarded gs gp hs hp prod hq tr size hb near
    (rationalLE_congr (.eqRefl _) (natCode_congr (by ipra_ring)) (discarded_product gs gp hs hp pr p r))

#print axioms retained_two

end LeanProofs.IPRA.Analysis.RationalProjectedEnergy
