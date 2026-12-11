import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaAbelLinearWeight
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.GaussianRationalAbel
import IPRADerivations.Analysis.RationalArithmetic.Complex.GaussianFieldTactics
import IPRADerivations.Core.SpecializeTactic
import IPRADerivations.Analysis.Euler.Integration.Incomplete.IntegerValues.GaussianEulerIncompleteFactorialDenominator

/-! The positive variation majorants for linearly weighted Gaussian
rows telescope to two ordinary Gaussian sums and one endpoint. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaAbelLinearMass

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianDominantPairAlgebra (radiusPoint radius_congr radius_one)
open GaussianRationalAbel (productBody dropBody product_at drop_at finite_abel_eq)
open GaussianRationalFiniteSum (sum subst_sum)
open GaussianRationalHorner (canonical qadd qmul qzero)
open GaussianRationalMetric (qsub subst_qsub)
open GaussianRationalNaturalScale (natScale naturalPoint natScale_canonical natScale_congr natScale_as_product
  subst_natScale)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalSumAlgebra (qadd_associative)
open GaussianRationalSyntheticDivision (qone qadd_congr qmul_congr)
open GaussianReciprocalHorner (qmul_one_right qadd_commutative)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def linearBody (f : PTm 2) : PTm 2 := natScale (succ (var 0)) f
def dropRadiusBody (f : PTm 2) : PTm 2 :=
  qadd (natScale (succ (var 0)) (qsub f (shiftBody f))) (shiftBody f)

theorem linear_at (f : PTm 2) (i x : PTm n) :
    inst2 (linearBody f) i x = natScale (succ i) (inst2 f i x) := by
  simp only [linearBody, inst2, subst_natScale, PTm.subst_succ, Syn.subst_var, Matrix.cons_val_zero]

theorem radius_drop_at (f : PTm 2) (i x : PTm n) :
    inst2 (dropRadiusBody f) i x =
      qadd (natScale (succ i) (qsub (inst2 f i x) (inst2 f (succ i) x))) (inst2 f (succ i) x) := by
  change inst2 (GaussianRationalFiniteSum.addBody (natScale (succ (var 0)) (qsub f (shiftBody f)))
      (shiftBody f)) i x = _
  rw [GaussianRationalFiniteSum.inst2_addBody, inst2_shiftBody]
  change qadd (Syn.subst ![i,x] (natScale (succ (var 0)) (qsub f (shiftBody f)))) _ = _
  simp only [subst_natScale, subst_qsub, PTm.subst_succ, Syn.subst_var, Matrix.cons_val_zero]
  rw [← inst2, ← inst2, inst2_shiftBody]

/-- The Gaussian finite sum of ones is its exact natural radius. -/
theorem constant_one_sum (N x : PTm n) :
    Γ ⊢[PRAAx] sum (qone : PTm 2) N x ≐ radiusPoint N one := by
  let law (N x : PTm (n+1)) := sum (qone : PTm 2) N x ≐ radiusPoint N one
  have all : Γ ⊢[PRAAx] .all (law (var 0) (Syn.shift x)) := by
    ipra_qfind [law, subst_sum, GaussianDominantPairAlgebra.subst_radiusPoint]
    · exact GaussianRationalFiniteSum.sum_zero _ x
    · let i : PTm (n+1) := var 0
      have step := GaussianRationalFiniteSum.sum_succ (Γ := law i (Syn.shift x) :: Γ.map Fm.shift) (qone : PTm 2) i (Syn.shift x)
      have row : inst2 (qone : PTm 2) i (Syn.shift x) = qone := by
        simp [inst2, GaussianRationalSyntheticDivision.subst_qone]
      rw [row] at step
      exact step.eqTrans ((qadd_congr Prf.hyp0 (radius_one (Γ := law i (Syn.shift x) :: Γ.map Fm.shift)).eqSymm).eqTrans
        ((GaussianEulerIncompleteFactorialDenominator.radius_add_same i one one (le_refl one)).eqTrans
          (radius_congr (succ_eq_add_one i).eqSymm (.eqRefl one))))
  simpa only [law, Fm.subst_eq, subst_sum, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift,
    GaussianDominantPairAlgebra.subst_radiusPoint, PTm.subst_succ, PTm.subst_zero] using all.allE N

/-- The natural point and the radius at denominator one are equal. -/
theorem radius_natural (N : PTm n) : Γ ⊢[PRAAx] naturalPoint N ≐ radiusPoint N one := by
  have repr := GaussianRationalNaturalScale.natural_point_represents (Γ := Γ) N
  apply GaussianRationalHorner.canonical_unique _ _ _ one
    (GaussianRationalHorner.ofGaussian_canonical _ _ (le_refl one))
    (GaussianRationalHorner.ofGaussian_canonical _ _ (le_refl one)) (le_refl one) repr
  apply GaussianRationalHorner.represents_congr (.eqRefl _) _ (.eqRefl _)
    (GaussianDominantPairAlgebra.radius_represents N one (le_refl one))
  ipra_gauss_val_eq using [GaussianDominantPairAlgebra.radiusNumerator]

set_option maxHeartbeats 550000 in
/-- The whole positive budget equals the sum of the even rows, the
shifted even rows, and the last even row itself. -/
theorem unweighted_variation_budget (f : PTm 2) (N x : PTm n)
    (can : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift N) ⟶ canonical (inst2 f (var 0) (Syn.shift x))))
    (last : Γ ⊢[PRAAx] canonical (inst2 f N x)) :
    Γ ⊢[PRAAx] qadd (inst2 (linearBody f) N x) (sum (dropRadiusBody f) N x) ≐
      qadd (sum f N x) (qadd (sum (shiftBody f) N x) (inst2 f N x)) := by
  let g := dropBody (qone : PTm 2) f
  let q := inst2 f N x
  let s := sum g N x
  let t := sum (shiftBody f) N x
  have plain : Γ ⊢[PRAAx] sum (productBody (qone : PTm 2) f) N x ≐ sum f N x := by
    ipra_qsum_congr [hi] with [can]
    let i : PTm (n+1) := var 0
    let y := Syn.shift x
    let Δ := lt i (Syn.shift N) :: Γ.map Fm.shift
    ipra_specialize can at i as rowCanonical with [hi] using [Syn.subst_subst, Syn.up_succ]
    have term : inst2 (qone : PTm 2) i y = qone := by simp [inst2, GaussianRationalSyntheticDivision.subst_qone]
    change Δ ⊢[PRAAx] qmul (inst2 (qone : PTm 2) i y) (inst2 f i y) ≐ inst2 f i y
    rw [term]
    exact (qmul_commutative qone (inst2 f i y)).eqTrans (qmul_one_right _ rowCanonical)
  have abel := plain.eqSymm.eqTrans (finite_abel_eq (qone : PTm 2) f x N)
  have split : Γ ⊢[PRAAx] sum (dropRadiusBody f) N x ≐ qadd s t := by
    refine Prf.eqTrans ?_ (GaussianRationalFiniteSum.sum_add g (shiftBody f) N x)
    ipra_qsum_congr
    let i : PTm (n+1) := var 0
    let y := Syn.shift x
    let Δ := lt i (Syn.shift N) :: Γ.map Fm.shift
    let d := qsub (inst2 f i y) (inst2 f (succ i) y)
    rw [radius_drop_at, show g = dropBody (qone : PTm 2) f from rfl, drop_at]
    have radius := (natScale_as_product (Γ := Δ) (succ i) d).eqTrans
      (qmul_congr ((radius_natural (succ i)).eqTrans (constant_one_sum (succ i) y).eqSymm) (.eqRefl d))
    exact qadd_congr radius (.eqRefl _)
  have terminal : Γ ⊢[PRAAx] inst2 (linearBody f) N x ≐ qadd (qmul (sum (qone : PTm 2) N x) q) q := by
    rw [linear_at]
    have head := (natScale_as_product (Γ := Γ) N q).eqTrans
      (qmul_congr ((radius_natural N).eqTrans (constant_one_sum N x).eqSymm) (.eqRefl q))
    exact (natScale_congr (succ_eq_add_one N) (.eqRefl q)).eqTrans
      ((GaussianRationalNaturalScale.natScale_add N one q).eqTrans
        (qadd_congr head (GaussianRationalNaturalScale.natScale_one_canonical q last)))
  have regroup : Γ ⊢[PRAAx] qadd (qadd (qmul (sum (qone : PTm 2) N x) q) q) (qadd s t) ≐
      qadd (qadd (qmul (sum (qone : PTm 2) N x) q) s) (qadd t q) := by
    let a := qmul (sum (qone : PTm 2) N x) q
    have shift : Γ ⊢[PRAAx] qadd q (qadd s t) ≐ qadd s (qadd t q) :=
      (qadd_associative q s t).eqSymm.eqTrans
        ((qadd_congr (qadd_commutative q s) (.eqRefl t)).eqTrans
          ((qadd_associative s q t).eqTrans (qadd_congr (.eqRefl s) (qadd_commutative q t))))
    exact (qadd_associative a q (qadd s t)).eqTrans
      ((qadd_congr (.eqRefl a) shift).eqTrans (qadd_associative a s (qadd t q)).eqSymm)
  exact (qadd_congr terminal split).eqTrans (regroup.eqTrans (qadd_congr abel.eqSymm (.eqRefl _)))

#print axioms constant_one_sum
#print axioms unweighted_variation_budget

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaAbelLinearMass
