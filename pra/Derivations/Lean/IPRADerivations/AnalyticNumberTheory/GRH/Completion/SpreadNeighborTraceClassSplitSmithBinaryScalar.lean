import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitSmithBinaryRelation

/-! A single modified direction forces a rational point on a fixed conic. -/

set_option autoImplicit false
set_option maxHeartbeats 480000
set_option maxRecDepth 6500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith.Binary

open_ipra exports
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalRightMapRank (rightMap subst_rightMap)
open GaussianRationalHorner (qmul qadd qzero canonical ofGaussian subst_qmul subst_qadd)
open GaussianRationalMetric (qsub subst_qsub)
open GaussianRationalSyntheticDivision (qone qmul_congr qadd_congr qsub_congr)
open GaussianRationalNaturalScale (naturalPoint natural_point_mul natural_point_add natural_point_one subst_naturalPoint)
open ComplexLogarithmRemainder (oneCode)
open SpreadCodedKroneckerDeterminant
open SpreadMatrixTrace (same row read chain flip pre post assoc subst_same)
open SpreadCodedMatrixAlgebra
open SpreadCodedAdaptedNeighbor (integerCells_rightMap)
open SpreadNeighborSplitChart
open SpreadNeighborSplitWeak (width)
open SpreadCodedLatticeGeometry (diagSplit subst_diagSplit splitDiagVal splitDiagVal_lt splitDiagVal_mid
  splitDiagVal_tail subst_splitDiagVal rightMap_diagSplit_right_at)
open SpreadCodedTowerHenselSeed (qmul_naturalPoint_ofGaussian_oneCode)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {A B D N X Y U V L R K H J i j a b c p k q l u x y w : PTm n}
variable {C P F G W E Z M t m d r : PTm n}
open GaussianRationalNaturalScale (natural_point_zero)
open GaussianRationalHorner (subst_qzero)
open GaussianRationalSyntheticDivision (subst_qone qone_canonical)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianReciprocalHorner (qmul_one_right)
open GaussianRationalLagrangeCardinals (delta_equal delta_unequal)
open GaussianRationalFiberVandermonde (delta subst_delta)
open Denominator (prime_pos first_place second_place)
open SpreadCodedTraceFamily (codedRealify integerCells_codedRealify omegaBlock integerCells_omegaBlock
  unrealify0 unrealify1 unrealify0_canonical unrealify1_canonical unrealify1_integer
  subst_codedRealify okMul0 okMul1 matZero)
open GaussianRationalSyntheticDivision (qmul_zero_right qmul_zero_left)
variable {Q : PTm n}

open SpreadCodedTraceFamily (matZero_at)
def conic (a b : PTm n) :=
  qadd (qadd (qadd (qmul a a) (qmul b a)) (qmul (naturalPoint (num 2310)) (qmul b b))) b ≐ qzero

ipra_subst conic [subst_qadd,subst_qmul,subst_naturalPoint,subst_qzero]

theorem evaluate_relation
    (h : Γ ⊢[PRAAx] same (relation M N G H u) (matZero u u) u u)
    (m : Γ ⊢[PRAAx] single M u) (n' : Γ ⊢[PRAAx] single N u)
    (hu : Γ ⊢[PRAAx] lt zero u) (hj : Γ ⊢[PRAAx] lt j u) :
    let a := cell M zero zero
    let b := cell N zero zero
    let g := cell G zero j
    let r := cell H zero j
    Γ ⊢[PRAAx] qadd (qadd (qadd (qmul a g) (qmul b g))
      (qmul (naturalPoint (num 2310)) (qmul b r))) r ≐ qzero := by
  refine Prf.eqTrans ?_ ((read h hu hj).eqTrans (matZero_at _ _ _ _ hu hj))
  unfold relation
  refine Prf.eqTrans ?_ (matAdd_at _ _ _ _ _ _ hu hj).eqSymm
  refine qadd_congr (Prf.eqTrans ?_ (matAdd_at _ _ _ _ _ _ hu hj).eqSymm) (.eqRefl _)
  refine qadd_congr (Prf.eqTrans ?_ (matAdd_at _ _ _ _ _ _ hu hj).eqSymm)
    (Prf.eqTrans ?_ (matScale_at _ _ _ _ _ _ hu hj).eqSymm)
  · exact qadd_congr (single_mul m hu hu hj).eqSymm (single_mul n' hu hu hj).eqSymm
  · exact qmul_congr (.eqRefl _) (single_mul n' hu hu hj).eqSymm

theorem first_conic (h : Γ ⊢[PRAAx] inverses A B G H u)
    (f : Γ ⊢[PRAAx] canonicalCells H u u) (m : Γ ⊢[PRAAx] single B u) (hu : Γ ⊢[PRAAx] lt zero u) :
    Γ ⊢[PRAAx] conic (cell (rightMap G B u u u) zero zero) (cell (rightMap H B u u u) zero zero) :=
  evaluate_relation (relation_post B (relation_eq h f)) (single_pre _ m) (single_pre _ m) hu hu

theorem at_origin (h : Γ ⊢[PRAAx] inverses A B G H u)
    (f : Γ ⊢[PRAAx] canonicalCells H u u) (m : Γ ⊢[PRAAx] single B u) (hu : Γ ⊢[PRAAx] lt zero u)
    (a : Γ ⊢[PRAAx] cell (rightMap G B u u u) zero zero ≐ qzero)
    (b : Γ ⊢[PRAAx] cell (rightMap H B u u u) zero zero ≐ qzero)
    (hj : Γ ⊢[PRAAx] lt j u) : Γ ⊢[PRAAx] cell H zero j ≐ qzero := by
  have r := evaluate_relation (relation_eq h f) (single_pre _ m) (single_pre _ m) hu hj
  ipra_rw [a,b] at r using [subst_qmul,subst_qadd]
  refine Prf.eqTrans ?_ r
  have c := canonical_at f hu hj
  ipra_gauss_eq with [c]

#print axioms evaluate_relation
#print axioms first_conic
#print axioms at_origin

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith.Binary
