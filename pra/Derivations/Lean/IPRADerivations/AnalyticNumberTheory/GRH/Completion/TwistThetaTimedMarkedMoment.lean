import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaTimedMoment
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaMarkedMoment

/-! The marked-prime squared-norm inequality with the literal nonnegative
rational time factor of the finite theta moment. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaTimedMarkedMoment

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianDominantPairAlgebra (radiusPoint radiusNumerator radius_represents)
open GaussianRationalHorner (canonical_unique ofGaussian_canonical)
open GaussianEuclideanDistanceName (fraction fraction_represents)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalSyntheticDivision (qmul_congr)
open RationalAlgebra (multiply_commutative)
open RationalArithmetic (multiply multiply_monotone)
open RationalArgmin (rationalLE rationalLE_congr)
open RationalGaussianEmbedding (embed embed_multiply embed_canonical embed_from_representation)
open RationalGaussianRealPart (real_product)
open TwistChoiceSelection (parameters)
open TwistThetaFamilyReindex (moment)
open TwistThetaMarkedMoment (normMoment norm_moment_embed markedMoment marked_moment_le)
open TwistThetaTimedMoment (timedMoment)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The full scalar squared-norm moment with its common time factor. -/
def timedNormMoment (f : PTm 2) (N X U V x : PTm n) : PTm n :=
  multiply (fraction U V) (normMoment f N X x)

/-- The marked scalar squared-norm sub-sum with the same time factor. -/
def timedMarkedMoment (f detector : PTm 2) (N X U V x y : PTm n) : PTm n :=
  multiply (fraction U V) (markedMoment f detector N X x y)

private theorem time_point (U V : PTm n) (hV : Γ ⊢[PRAAx] le one V) :
    Γ ⊢[PRAAx] embed (fraction U V) ≐ radiusPoint U V :=
  canonical_unique _ _ (radiusNumerator U) V (embed_canonical _) (ofGaussian_canonical _ _ hV) hV
    (embed_from_representation _ _ _ (fraction_represents U V hV)) (radius_represents U V hV)

theorem timed_norm_moment_embed (f : PTm 2) (N X U V x : PTm n) (hV : Γ ⊢[PRAAx] le one V) :
    Γ ⊢[PRAAx] embed (timedNormMoment f N X U V x) ≐ timedMoment f N X U V x :=
  (embed_multiply (fraction U V) (normMoment f N X x)).eqTrans
    (qmul_congr (time_point U V hV) (norm_moment_embed f N X x))

theorem timed_moment_real (f : PTm 2) (N X U V x : PTm n) (hV : Γ ⊢[PRAAx] le one V) :
    Γ ⊢[PRAAx] multiply (fraction U V) (fstT (moment f N X x)) ≐ fstT (timedMoment f N X U V x) := by
  let t := fraction U V
  let m := moment f N X x
  have real := (congrFst (qmul_congr (time_point U V hV).eqSymm (.eqRefl m))).eqTrans
    ((congrFst (qmul_commutative (embed t) m)).eqTrans (real_product m t))
  exact (multiply_commutative t (fstT m)).eqTrans real.eqSymm

/-- At the original cutoff, marking can only decrease the actual
time-scaled squared-norm moment. -/
theorem timed_marked_moment_le (f detector : PTm 2) (N X U V x q a y : PTm n)
    (hV : Γ ⊢[PRAAx] le one V) :
    Γ ⊢[PRAAx] rationalLE (timedMarkedMoment f detector N X U V x (parameters q a y))
      (fstT (timedMoment f N X U V x)) := by
  have rep := fraction_represents U V hV
  have positive := GaussianRationalL1.nonnegative_of_representation _ _ _ hV rep
  have weighted := multiply_monotone (fraction U V) _ _ positive (marked_moment_le f detector N X x q a y)
  exact rationalLE_congr (.eqRefl _) (timed_moment_real f N X U V x hV) weighted

#print axioms timed_norm_moment_embed
#print axioms timed_marked_moment_le

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaTimedMarkedMoment
