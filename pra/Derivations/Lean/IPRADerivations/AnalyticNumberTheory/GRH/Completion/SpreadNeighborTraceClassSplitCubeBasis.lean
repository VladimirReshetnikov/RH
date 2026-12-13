import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitCubeProduct

/-! A natural integral frame with determinant −1 and an exact signed inverse.
Both programs preserve p-integrality at every prime. -/

set_option autoImplicit false
set_option maxHeartbeats 400000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitChart

open_ipra exports
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalNaturalScale (naturalPoint subst_naturalPoint natural_point_zero natural_point_one
  natural_point_add natural_point_mul)
open GaussianRationalRightMapRank (rightMap right_map_cell subst_rightMap)
open SpreadNeighborSplitWeak (liftTable lift_at natural_chart subst_liftTable)
open SpreadNeighborTraceForm (pull subst_pull)
open SpreadCodedPAdicIntegrality
open SpreadCodedMatrixAlgebra
open SpreadNeighborOrdinaryBlock (block block00 block01 block10 block11 lt_two_cases)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p q i j k x y : PTm n}

open GaussianRationalLagrangeCardinals (delta_equal delta_unequal)
open GaussianRationalSyntheticDivision (qsub_congr)
open GaussianRationalMetric (qsub)
open GaussianRationalHorner (qadd)
open SpreadMatrixTrace (same chain)
open SpreadNeighborOrdinaryBlock (same_of_cells)

def frame (x w : PTm n) := four x (x*w+one) one w
def back (x w : PTm n) := matSub (four zero (x*w+one) one zero) (four w zero zero x) two two

ipra_subst frame [subst_four]
ipra_subst back [subst_matSub,subst_four]

theorem back_integral (x w : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] matIntegral p (back x w) two two :=
  matDivisible_matSub hp (four_chart _ _ _ _ hp).andE₂ (four_chart _ _ _ _ hp).andE₂

private theorem cancel (a b : PTm n) :
    Γ ⊢[PRAAx] qsub (qadd (naturalPoint a) (naturalPoint b)) (naturalPoint b) ≐ naturalPoint a := by
  unfold naturalPoint
  ipra_gauss_eq

private theorem balance {A B x y z : PTm n}
    (hi : Γ ⊢[PRAAx] lt i two) (hj : Γ ⊢[PRAAx] lt j two)
    (ha : Γ ⊢[PRAAx] cell A i j ≐ naturalPoint x)
    (hb : Γ ⊢[PRAAx] cell B i j ≐ naturalPoint y)
    (hz : Γ ⊢[PRAAx] cell (matId two) i j ≐ naturalPoint z)
    (e : Γ ⊢[PRAAx] x ≐ z+y) :
    Γ ⊢[PRAAx] cell (matSub A B two two) i j ≐ cell (matId two) i j :=
  (matSub_at _ _ _ _ _ _ hi hj).eqTrans
    ((qsub_congr (ha.eqTrans ((natural_congr e).eqTrans (natural_point_add _ _).eqSymm)) hb).eqTrans
      ((cancel z y).eqTrans hz.eqSymm))

theorem frame_inverse (x w : PTm n) :
    Γ ⊢[PRAAx] same (rightMap (frame x w) (back x w) two two two) (matId two) two two := by
  have ne : Γ ⊢[PRAAx] neg ((zero : PTm n) ≐ one) :=
    .impI (lt_irrefl zero _ (lt_congr (.eqRefl zero) Prf.hyp0.eqSymm (le_refl one)))
  have en : Γ ⊢[PRAAx] neg ((one : PTm n) ≐ zero) := .impI (.impE ne.wk Prf.hyp0.eqSymm)
  refine chain (rightMap_sub_right _ _ _ _ _ _) (same_of_cells ?_ ?_ ?_ ?_)
  · refine balance lo lo
      (dot_two lo lo (four00 _ _ _ _) (four01 _ _ _ _) (four00 _ _ _ _) (four10 _ _ _ _))
      (dot_two lo lo (four00 _ _ _ _) (four01 _ _ _ _) (four00 _ _ _ _) (four10 _ _ _ _))
      ((matId_at _ _ _ lo lo).eqTrans ((delta_equal _ _ (.eqRefl _)).eqTrans natural_point_one.eqSymm)) ?_
    ipra_ring
  · refine balance lo hi
      (dot_two lo hi (four00 _ _ _ _) (four01 _ _ _ _) (four01 _ _ _ _) (four11 _ _ _ _))
      (dot_two lo hi (four00 _ _ _ _) (four01 _ _ _ _) (four01 _ _ _ _) (four11 _ _ _ _))
      ((matId_at _ _ _ lo hi).eqTrans ((delta_unequal _ _ ne).eqTrans natural_point_zero.eqSymm)) ?_
    ipra_ring
  · refine balance hi lo
      (dot_two hi lo (four10 _ _ _ _) (four11 _ _ _ _) (four00 _ _ _ _) (four10 _ _ _ _))
      (dot_two hi lo (four10 _ _ _ _) (four11 _ _ _ _) (four00 _ _ _ _) (four10 _ _ _ _))
      ((matId_at _ _ _ hi lo).eqTrans ((delta_unequal _ _ en).eqTrans natural_point_zero.eqSymm)) ?_
    ipra_ring
  · refine balance hi hi
      (dot_two hi hi (four10 _ _ _ _) (four11 _ _ _ _) (four01 _ _ _ _) (four11 _ _ _ _))
      (dot_two hi hi (four10 _ _ _ _) (four11 _ _ _ _) (four01 _ _ _ _) (four11 _ _ _ _))
      ((matId_at _ _ _ hi hi).eqTrans ((delta_equal _ _ (.eqRefl _)).eqTrans natural_point_one.eqSymm)) ?_
    ipra_ring

#print axioms frame_inverse

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitChart
