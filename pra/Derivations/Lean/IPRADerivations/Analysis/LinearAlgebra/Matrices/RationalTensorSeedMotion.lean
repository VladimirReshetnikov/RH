import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalPermutationCommutation
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalTensorMotion
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalTensorSeeds

/-! # Two-sided translation of tensor seeds

Rows are indexed by tuple ranks. Columns use the corresponding tensor
indices. Subtraction and tensor powers preserve simultaneous translation
of both indices, including the subtraction that selects a marked place. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 24000

namespace LeanProofs.IPRA.Analysis

open_ipra
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded.Tuple
  (total subst_total args subst_args motion subst_motion motion_at motion_lt permutes_motion
    toPower toPower_lt permutes_power)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalPermutationSum (range_at)
open RationalArgmin (rationalEq rationalEq_congr subst_rationalEq)
open RationalDivision (rationalEq_of_eq rationalEq_symm rationalEq_trans subtract_rationalEq_congr)
open RationalMatrixAlgebra (identityMat subst_identityMat cell_congr)
open RationalMatrixTraceAndProjectors (matSub subst_matSub matSub_at)
open RationalPermutationMatrix (invariant_at invariant_of_commutes mul_at)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p d f A C i j a b : PTm n}

namespace RationalTensorPower

theorem stable_id (hp : Γ ⊢[PRAAx] le two p) (d f : PTm n) :
    Γ ⊢[PRAAx] stable (identityMat (total p d f)) p d f := by
  simp only [stable,stableColumns,stableRow,stablePair,stableAt,SumTactics.inst2_var0]
  ipra_enter [hi,hj,ha,hb] with [hp] using
    [subst_total,subst_motion,subst_rationalEq,subst_cell,subst_identityMat,subst_inst2]
  have perm := permutes_motion hp ha hb
  have h := invariant_of_commutes perm (RationalCyclicAction.flip (RationalCyclicAction.commute_id _ _))
  exact rationalEq_congr (cell_congr (.eqRefl _) (motion_at _ _ _ _ _ _) (motion_at _ _ _ _ _ _))
    (.eqRefl _) (invariant_at h hi hj)

private theorem sub_cell {m i' j' : PTm n}
    (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j m)
    (hi' : Γ ⊢[PRAAx] lt i' m) (hj' : Γ ⊢[PRAAx] lt j' m)
    (hA : Γ ⊢[PRAAx] rationalEq (cell A i j) (cell A i' j'))
    (hC : Γ ⊢[PRAAx] rationalEq (cell C i j) (cell C i' j')) :
    Γ ⊢[PRAAx] rationalEq (cell (matSub A C m m) i j) (cell (matSub A C m m) i' j') :=
  rationalEq_of_eq ((matSub_at A C m m i j hi hj).eqTrans ((subtract_rationalEq_congr hA hC).eqTrans
    (matSub_at A C m m i' j' hi' hj').eqSymm))

theorem stable_sub (hp : Γ ⊢[PRAAx] le two p) (hA : Γ ⊢[PRAAx] stable A p d f)
    (hC : Γ ⊢[PRAAx] stable C p d f) :
    Γ ⊢[PRAAx] stable (matSub A C (total p d f) (total p d f)) p d f := by
  simp only [stable,stableColumns,stableRow,stablePair,stableAt,SumTactics.inst2_var0]
  ipra_enter [hi,hj,ha,hb] with [hp,hA,hC] using
    [subst_total,subst_motion,subst_rationalEq,subst_cell,subst_matSub,subst_stable]
  exact sub_cell (motion_lt hp hi ha hb) (motion_lt hp hj ha hb) hi hj
    (stable_at hA hi hj ha hb) (stable_at hC hi hj ha hb)

theorem aggregate_motion_at (hp : Γ ⊢[PRAAx] le two p) (hA : Γ ⊢[PRAAx] stable A p d one)
    (hC : Γ ⊢[PRAAx] stable C p d one)
    (hi : Γ ⊢[PRAAx] lt i (total p d f)) (hj : Γ ⊢[PRAAx] lt j (total p d f))
    (ha : Γ ⊢[PRAAx] lt a (total p d f)) (hb : Γ ⊢[PRAAx] lt b (total p d f)) :
    let T := aggregate A C (total p d one) f
    let e := fun z => inst2 toPower z (args p d f)
    Γ ⊢[PRAAx] rationalEq (cell T (e (motion p d f i a b)) (e (motion p d f j a b)))
      (cell T (e i) (e j)) :=
  sub_cell (toPower_lt hp (motion_lt hp hi ha hb)) (toPower_lt hp (motion_lt hp hj ha hb))
    (toPower_lt hp hi) (toPower_lt hp hj) (power_stable_at hp hA hi hj ha hb)
    (power_stable_at hp (stable_sub hp hA hC) hi hj ha hb)

#print axioms stable_id
#print axioms stable_sub
#print axioms aggregate_motion_at

end RationalTensorPower

namespace RationalProjectedEnergy.Regular

open RationalTensorPower (stable stableColumns stableRow stablePair stableAt subst_stable stable_id aggregate aggregate_motion_at)

theorem tensorSeeds_motion_at_of_stable (hp : Γ ⊢[PRAAx] le two p)
    (hA : Γ ⊢[PRAAx] stable A p d one) (hC : Γ ⊢[PRAAx] stable C p d one)
    (hi : Γ ⊢[PRAAx] lt i (total p d f)) (hj : Γ ⊢[PRAAx] lt j (total p d f))
    (ha : Γ ⊢[PRAAx] lt a (total p d f)) (hb : Γ ⊢[PRAAx] lt b (total p d f)) :
    let W := tensorSeeds p d f A C
    let e := fun z => inst2 toPower z (args p d f)
    Γ ⊢[PRAAx] rationalEq (cell W (motion p d f i a b) (e (motion p d f j a b))) (cell W i (e j)) := by
  intro W e
  let T := aggregate A C (total p d one) f
  have r := (permutes_power d f hp).andE₁
  exact rationalEq_trans (mul_at T r (motion_lt hp hi ha hb) (range_at _ _ _ _ r (motion_lt hp hj ha hb)))
    (rationalEq_trans (aggregate_motion_at hp hA hC hi hj ha hb)
      (rationalEq_symm (mul_at T r hi (range_at _ _ _ _ r hj))))

theorem tensorSeeds_motion_at (hp : Γ ⊢[PRAAx] le two p) (h : Γ ⊢[PRAAx] stable C p d one)
    (hi : Γ ⊢[PRAAx] lt i (total p d f)) (hj : Γ ⊢[PRAAx] lt j (total p d f))
    (ha : Γ ⊢[PRAAx] lt a (total p d f)) (hb : Γ ⊢[PRAAx] lt b (total p d f)) :
    let W := tensorSeeds p d f (identityMat (total p d one)) C
    let e := fun z => inst2 toPower z (args p d f)
    Γ ⊢[PRAAx] rationalEq (cell W (motion p d f i a b) (e (motion p d f j a b))) (cell W i (e j)) :=
  tensorSeeds_motion_at_of_stable hp (stable_id hp d one) h hi hj ha hb

theorem stable_tensorSeeds (f : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (hA : Γ ⊢[PRAAx] stable A p d one) (hC : Γ ⊢[PRAAx] stable C p d one) :
    Γ ⊢[PRAAx] stableColumns toPower (tensorSeeds p d f A C) p d f (args p d f) := by
  dsimp only [stableColumns,stableRow,stablePair,stableAt]
  ipra_enter [hi,hj,ha,hb] with [hp,hA,hC] using [subst_stable,subst_total,subst_args,
    subst_tensorSeeds,subst_inst2,subst_cell,subst_motion,subst_rationalEq]
  exact tensorSeeds_motion_at_of_stable hp hA hC hi hj ha hb

#print axioms stable_tensorSeeds
#print axioms tensorSeeds_motion_at_of_stable
#print axioms tensorSeeds_motion_at

end RationalProjectedEnergy.Regular

end LeanProofs.IPRA.Analysis
