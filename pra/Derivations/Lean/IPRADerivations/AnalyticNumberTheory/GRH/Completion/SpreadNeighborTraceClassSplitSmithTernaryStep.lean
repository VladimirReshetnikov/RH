import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitSmithTernaryPower

/-! Multiplying a matrix transition by successive powers realizes
the integral divided differences at every active cell. -/

set_option autoImplicit false
set_option maxHeartbeats 360000
set_option maxRecDepth 6500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith.Ternary

open_ipra exports
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GapDecision (zabs zabs_congr zabs_scale zabs_tri zabs_neg subst_zabs)
open LeanProofs.IPRA.Foundations.BoundedSyntax (BFm)
open RationalSupMetric (numeratorOf subst_numeratorOf)

variable {n : ℕ} {Γ : List (Fm PTm n)}


open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalRightMapRank (rightMap subst_rightMap)
open GaussianRationalHorner (qmul qadd subst_qmul subst_qadd)
open GaussianRationalMetric (qsub subst_qsub)
open GaussianRationalSyntheticDivision (qmul_congr qadd_congr qsub_congr)
open SpreadCodedKroneckerDeterminant (isIntCell isIntCell_congr integerCells integerRow integerCells_at
  subst_integerCells subst_integerRow subst_isIntCell isIntCell_signed eq_signed_of_isIntCell)
open SpreadMatrixTrace (same row read chain flip pre post assoc subst_same)
open SpreadCodedMatrixAlgebra
open SourceCoefficientReductionSignedScalar (signed signed_add signed_mul signed_neg signed_congr subst_signed)
open SpreadCodedAdaptedNeighbor (integerCells_rightMap)

variable {A B D N X Y U V i j a b : PTm n}
local notation "triple" => signed (num 3) zero


def stage (D N j X : PTm n) := rightMap (iter D N j) X N N N

def incline (D N Y X : PTm n) :=
  same (matSub Y X N N) (matScale triple (rightMap D X N N N) N N) N N

ipra_subst stage [subst_rightMap,subst_iter]
ipra_subst incline [subst_same,subst_matSub,subst_matScale,subst_signed,subst_rightMap]

theorem start_stage (D : PTm n) (x : Γ ⊢[PRAAx] integerCells X N) :
    Γ ⊢[PRAAx] same (stage D N zero X) X N N := by
  unfold stage
  ipra_rw [iter_zero] using [subst_same,subst_rightMap]
  exact rightMap_id_left _ _ _ (integer_canonical x)

theorem stage_step (j : PTm n) (h : Γ ⊢[PRAAx] incline D N Y X) :
    Γ ⊢[PRAAx] same (matSub (stage D N j Y) (stage D N j X) N N)
      (matScale triple (stage D N (succ j) X) N N) N N := by
  unfold stage
  ipra_rw [iter_step] using [subst_same,subst_matSub,subst_matScale,subst_rightMap]
  exact chain (flip (rightMap_sub_right _ _ _ _ _ _)) (chain (pre (iter D N j) N h)
    (chain (rightMap_scale_right _ _ _ _ _ _)
      (matScale_congr (.eqRefl _) (flip (assoc _ _ _ _ _ _ _)))))

theorem stage_int (d : Γ ⊢[PRAAx] integerCells D N) (x : Γ ⊢[PRAAx] integerCells X N)
    (ha : Γ ⊢[PRAAx] lt a N) (hb : Γ ⊢[PRAAx] lt b N)
    (u : Γ ⊢[PRAAx] U ≐ cell (stage D N j X) a b) : Γ ⊢[PRAAx] isIntCell U :=
  isIntCell_congr u.eqSymm (integerCells_at (integerCells_rightMap (iter_integer j d) x) ha hb)

theorem stage_rule (d : Γ ⊢[PRAAx] integerCells D N) (x : Γ ⊢[PRAAx] integerCells X N)
    (y : Γ ⊢[PRAAx] integerCells Y N) (h : Γ ⊢[PRAAx] incline D N Y X)
    (ha : Γ ⊢[PRAAx] lt a N) (hb : Γ ⊢[PRAAx] lt b N)
    (u : Γ ⊢[PRAAx] U ≐ cell (stage D N j Y) a b)
    (v : Γ ⊢[PRAAx] V ≐ cell (stage D N j X) a b)
    (w : Γ ⊢[PRAAx] A ≐ cell (stage D N (succ j) X) a b) :
    Γ ⊢[PRAAx] ZT.eq (numOf U) (numOf V + ZT.ofNat (num 3)*numOf A) := by
  refine read_rule (stage_int d y ha hb u) (stage_int d x ha hb v) (stage_int d x ha hb w) ?_
  exact (qsub_congr u v).eqTrans ((matSub_at _ _ _ _ _ _ ha hb).eqSymm.eqTrans
    ((read (stage_step j h) ha hb).eqTrans ((matScale_at _ _ _ _ _ _ ha hb).eqTrans
      (qmul_congr (.eqRefl _) w.eqSymm))))

#print axioms start_stage
#print axioms stage_step
#print axioms stage_int
#print axioms stage_rule

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith.Ternary
