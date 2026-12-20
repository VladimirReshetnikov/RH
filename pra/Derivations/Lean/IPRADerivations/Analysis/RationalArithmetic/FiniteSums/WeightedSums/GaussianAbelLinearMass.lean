import IPRADerivations.Core.LogicTactics
import IPRADerivations.Core.InductTactics
import IPRADerivations.Analysis.RationalArithmetic.Embeddings.GaussianNaturalFraction
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.QSumTactics
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.GaussianRationalAbel
import IPRADerivations.Core.SpecializeTactic

/-! The positive variation majorants for linearly weighted Gaussian
rows telescope to two ordinary Gaussian sums and one endpoint. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianAbelLinearMass

open_ipra
open GaussianDominantPairAlgebra (radiusPoint radius_congr radius_one)
open GaussianRationalAbel (productBody dropBody drop_at finite_abel_eq)
open GaussianRationalFiniteSum (sum subst_sum)
open GaussianRationalHorner (canonical qadd qmul)
open GaussianRationalMetric (qsub subst_qsub)
open GaussianRationalNaturalScale (natScale naturalPoint natScale_congr subst_natScale)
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

private theorem one_at (i x : PTm n) : inst2 (qone : PTm 2) i x = qone := by
  simp [inst2, GaussianRationalSyntheticDivision.subst_qone]

/-- The Gaussian finite sum of ones is its exact natural radius. -/
theorem constant_one_sum (N x : PTm n) :
    Γ ⊢[PRAAx] sum (qone : PTm 2) N x ≐ radiusPoint N one := by
  ipra_induct N using [subst_sum, GaussianDominantPairAlgebra.subst_radiusPoint]
  · exact GaussianRationalFiniteSum.sum_zero _ _
  · ipra_step [ih] using [subst_sum, GaussianDominantPairAlgebra.subst_radiusPoint]
    refine (GaussianRationalFiniteSum.sum_succ _ _ _).eqTrans ?_
    rw [one_at]
    exact (qadd_congr ih radius_one.eqSymm).eqTrans
      ((GaussianNaturalFraction.radius_add_same _ _ _ (le_refl one)).eqTrans
        (radius_congr (succ_eq_add_one _).eqSymm (.eqRefl one)))

theorem radius_natural (N : PTm n) : Γ ⊢[PRAAx] naturalPoint N ≐ radiusPoint N one :=
  GaussianNaturalFraction.natural_radius N

set_option maxHeartbeats 550000 in
/-- The whole positive budget equals the sum of the original rows, the
shifted rows, and the final row. -/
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
    ipra_scope i sh Δ
    let y := sh x
    ipra_specialize can at i as rowCanonical with [hi] using [Syn.subst_subst, Syn.up_succ]
    rw [one_at]
    exact (qmul_commutative qone (inst2 f i y)).eqTrans (qmul_one_right _ rowCanonical)
  have abel := plain.eqSymm.eqTrans (finite_abel_eq (qone : PTm 2) f x N)
  have split : Γ ⊢[PRAAx] sum (dropRadiusBody f) N x ≐ qadd s t := by
    refine Prf.eqTrans ?_ (GaussianRationalFiniteSum.sum_add g (shiftBody f) N x)
    ipra_qsum_congr
    ipra_scope i sh Δ
    let y := sh x
    let d := qsub (inst2 f i y) (inst2 f (succ i) y)
    rw [radius_drop_at, show g = dropBody (qone : PTm 2) f from rfl, drop_at]
    have radius := (GaussianNaturalFraction.natScale_at_radius (Γ := Δ) (succ i) d).eqTrans
      (qmul_congr (constant_one_sum (succ i) y).eqSymm (.eqRefl d))
    exact qadd_congr radius (.eqRefl _)
  have terminal : Γ ⊢[PRAAx] inst2 (linearBody f) N x ≐ qadd (qmul (sum (qone : PTm 2) N x) q) q := by
    rw [linear_at]
    have head := (GaussianNaturalFraction.natScale_at_radius (Γ := Γ) N q).eqTrans
      (qmul_congr (constant_one_sum N x).eqSymm (.eqRefl q))
    exact (natScale_congr (succ_eq_add_one N) (.eqRefl q)).eqTrans
      ((GaussianRationalNaturalScale.natScale_add N one q).eqTrans
        (qadd_congr head (GaussianRationalNaturalScale.natScale_one_canonical q last)))
  have regroup : Γ ⊢[PRAAx] qadd (qadd (qmul (sum (qone : PTm 2) N x) q) q) (qadd s t) ≐
      qadd (qadd (qmul (sum (qone : PTm 2) N x) q) s) (qadd t q) := by
    let a := qmul (sum (qone : PTm 2) N x) q
    exact (qadd_associative (qadd a q) s t).eqSymm.eqTrans
      ((GaussianRationalSumAlgebra.shuffle_four a q s t).eqTrans
        (qadd_congr (.eqRefl _) (qadd_commutative q t)))
  exact (qadd_congr terminal split).eqTrans (regroup.eqTrans (qadd_congr abel.eqSymm (.eqRefl _)))

#print axioms constant_one_sum
#print axioms unweighted_variation_budget

end LeanProofs.IPRA.Analysis.GaussianAbelLinearMass
