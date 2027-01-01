import IPRADerivations.Analysis.Geometry.Distances.GaussianEuclideanDistanceName
import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.PowerRootReductionAndLowerFloors

/-! # Exact normalization of a Gaussian integer power

If the squared norm of p is N and N^d = Y N^(2v), the scalar
N^v p^d / N^d has squared norm 1/Y. All coordinates are rational. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianLevelScalar

open_ipra
open ComplexLogarithmRemainder (scale power normSq normSq_scale subst_scale subst_power)
open GaussianEuclideanDistanceName (fraction fraction_represents)
open GaussianRationalHorner (ofGaussian subst_ofGaussian ofGaussian_represents)
open GaussianRationalMetric (qnormSq qnormSq_canonical qnormSq_represents)
open PowerRootReductionAndLowerFloors (normSq_power)
open RationalArgmin (rationalLE rationalLE_congr reflexive)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def scalar (p N d v : PTm n) :=
  ofGaussian (scale (pw N v) (power p d)) (pw N d)

ipra_subst scalar [subst_ofGaussian,subst_scale,subst_power]

variable {p N d v Y : PTm n}

theorem scalar_norm (hp : Γ ⊢[PRAAx] normSq p ≐ N) (hn : Γ ⊢[PRAAx] le one N)
    (hy : Γ ⊢[PRAAx] le one Y) (split : Γ ⊢[PRAAx] pw N d ≐ Y * pw N (two*v)) :
    Γ ⊢[PRAAx] qnormSq (scalar p N d v) ≐ fraction one Y := by
  have hd := pw_one_le hn d
  have num : Γ ⊢[PRAAx] normSq (scale (pw N v) (power p d)) ≐ pw N (two*v)*pw N d :=
    (normSq_scale _ _).eqTrans (congrMul (Common.pw_double N v).eqSymm
      ((normSq_power p d).eqTrans (congrAp2 powF (.eqRefl d) hp)))
  have cleared : Γ ⊢[PRAAx] normSq (scale (pw N v) (power p d))*Y ≐ one*(pw N d*pw N d) := by
    refine (congrMul num (.eqRefl Y)).eqTrans ?_
    exact Prf.eqTrans (t := one*((Y*pw N (two*v))*pw N d)) (by ipra_ring)
      (congrMul (.eqRefl _) (congrMul split.eqSymm (.eqRefl _)))
  refine RationalFiniteSum.canonical_equal _ _ _ _ _ _
    (qnormSq_canonical _) (RationalNormalForm.normalize_well_formed _ _ hy)
    (qnormSq_represents _ _ _ hd (ofGaussian_represents _ _ hd))
    (fraction_represents _ _ hy) (Common.one_le_mul _ _ hd hd) hy ?_
  apply ZT.derive
  simpa only [ZT.toZ_mul,ZT.toZ_ofNat,IPRA.Q.mk_mul,map_mul] using natEq cleared

theorem scalar_bound (hp : Γ ⊢[PRAAx] normSq p ≐ N) (hn : Γ ⊢[PRAAx] le one N)
    (hy : Γ ⊢[PRAAx] le one Y) (split : Γ ⊢[PRAAx] pw N d ≐ Y * pw N (two*v)) :
    Γ ⊢[PRAAx] rationalLE (qnormSq (scalar p N d v)) (fraction one Y) :=
  rationalLE_congr (scalar_norm hp hn hy split).eqSymm (.eqRefl _) (reflexive _)

#print axioms subst_scalar
#print axioms scalar_norm
#print axioms scalar_bound

end LeanProofs.IPRA.Analysis.GaussianLevelScalar
