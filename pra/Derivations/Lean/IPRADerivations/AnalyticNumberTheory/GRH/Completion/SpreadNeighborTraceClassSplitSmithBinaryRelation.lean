import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitSmithBinaryEliminate

/-! The first-column equation for the inverse imaginary block. -/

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
open GaussianRationalHorner (canonical_congr)

private theorem cancel (h : Γ ⊢[PRAAx] qadd (qadd a b) c ≐ qzero)
    (d : Γ ⊢[PRAAx] qsub b x ≐ y) :
    Γ ⊢[PRAAx] qadd (qadd (qadd a c) x) y ≐ qzero := by
  refine Prf.eqTrans ?_ h
  refine (qadd_congr (.eqRefl _) d.eqSymm).eqTrans ?_
  ipra_gauss_eq

def relation (M N G H u : PTm n) :=
  let y := rightMap M G u u u
  let z := rightMap N G u u u
  let w := matScale (naturalPoint (num 2310)) (rightMap N H u u u) u u
  matAdd (matAdd (matAdd y z u u) w u u) H u u

ipra_subst relation [subst_rightMap,subst_matAdd,subst_matScale,subst_naturalPoint]

theorem relation_eq (h : Γ ⊢[PRAAx] inverses A B G H u)
    (f : Γ ⊢[PRAAx] canonicalCells H u u) :
    Γ ⊢[PRAAx] same (relation (rightMap G B u u u) (rightMap H B u u u) G H u)
      (matZero u u) u u := by
  have r := eliminate_real h f
  have s := eliminate_imag h
  unfold same row
  ipra_enter [hi,hj] with [r,s] using [subst_same,subst_relation,subst_rightMap,subst_matScale,
    subst_naturalPoint,subst_matSub,subst_matAdd,SpreadCodedTraceFamily.subst_matZero]
  unfold relation
  have a := (qadd_congr (matAdd_at _ _ _ _ _ _ hi hj).eqSymm (.eqRefl _)).eqTrans
    ((matAdd_at _ _ _ _ _ _ hi hj).eqSymm.eqTrans ((read s hi hj).eqTrans (matZero_at _ _ _ _ hi hj)))
  have b := (matSub_at _ _ _ _ _ _ hi hj).eqSymm.eqTrans (read r hi hj)
  refine (matAdd_at _ _ _ _ _ _ hi hj).eqTrans (Prf.eqTrans ?_ (matZero_at _ _ _ _ hi hj).eqSymm)
  exact (qadd_congr ((matAdd_at _ _ _ _ _ _ hi hj).eqTrans
    (qadd_congr (matAdd_at _ _ _ _ _ _ hi hj) (.eqRefl _))) (.eqRefl _)).eqTrans (cancel a b)

theorem relation_post (B : PTm n)
    (h : Γ ⊢[PRAAx] same (relation M N G H u) (matZero u u) u u) :
    Γ ⊢[PRAAx] same (relation M N (rightMap G B u u u) (rightMap H B u u u) u)
      (matZero u u) u u := by
  have g := chain (post B u h) (zero_left B u)
  exact chain (flip (chain (rightMap_add_left _ _ _ _ _ _)
    (matAdd_congr (chain (rightMap_add_left _ _ _ _ _ _)
      (matAdd_congr (chain (rightMap_add_left _ _ _ _ _ _)
        (matAdd_congr (assoc _ _ _ _ _ _ _) (assoc _ _ _ _ _ _ _)))
        (chain (rightMap_scale_left _ _ _ _ _ _) (matScale_congr (.eqRefl _) (assoc _ _ _ _ _ _ _)))))
      (same_refl _ _ _)))) g

#print axioms relation_eq
#print axioms relation_post

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith.Binary
