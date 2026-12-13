import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitSmithBinarySquare
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitSmithBinaryComplete

/-! The nonzero conic point yields a positive solution of a natural-number equation. -/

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

open Slim (size size_nil)
open GaussianRationalRightMapRank (rightMap)
open GaussianReciprocalHorner (qmul_associative)
open GaussianRationalHorner (qmul_canonical)

def normEq (d x y : PTm n) :=
  x*x + num 9239*(y*y) ≐ num 4*d*y

ipra_subst normEq
private theorem collapse (h : Γ ⊢[PRAAx] qadd (qadd (qadd (qmul X X) (qmul Y X))
    (qmul D (qmul Y Y))) (qmul U Y) ≐ qzero) (f : Γ ⊢[PRAAx] Y ≐ qzero) :
    Γ ⊢[PRAAx] qmul X X ≐ qzero := by
  have z := qadd_congr (qadd_congr
    (qadd_congr (.eqRefl (qmul X X)) (qmul_congr f (.eqRefl X)))
    (qmul_congr (.eqRefl D) (qmul_congr f f))) (qmul_congr (.eqRefl U) f)
  exact Prf.eqTrans (by ipra_gauss_eq) (z.eqSymm.eqTrans h)


theorem cancel_natural (hd : Γ ⊢[PRAAx] le one d) (c : Γ ⊢[PRAAx] canonical x)
    (h : Γ ⊢[PRAAx] qmul (naturalPoint d) x ≐ qzero) : Γ ⊢[PRAAx] x ≐ qzero := by
  have v := (qmul_commutative (Γ := Γ) (ofGaussian oneCode d) (naturalPoint d)).eqTrans
    (qmul_naturalPoint_ofGaussian_oneCode hd)
  exact (qmul_one_right _ c).eqSymm.eqTrans ((qmul_commutative _ _).eqTrans
    ((qmul_congr v.eqSymm (.eqRefl _)).eqTrans ((qmul_associative _ _ _).eqTrans
      ((qmul_congr (.eqRefl _) h).eqTrans (qmul_zero_right _)))))

theorem positive_y (hd : Γ ⊢[PRAAx] le one d) (c : Γ ⊢[PRAAx] canonical a)
    (f : Γ ⊢[PRAAx] canonical b) (h : Γ ⊢[PRAAx] conic a b)
    (g : Γ ⊢[PRAAx] neg ((a ≐ qzero) ⋏ (b ≐ qzero)))
    (x : Γ ⊢[PRAAx] isIntCell (qmul (naturalPoint d) a))
    (y : Γ ⊢[PRAAx] isIntCell (qmul (naturalPoint d) b)) :
    Γ ⊢[PRAAx] lt zero (size (qmul (naturalPoint d) b)) := by
  have e := clear_eq (naturalPoint d) h
  ipra_cases (lt_or_le zero (size (qmul (naturalPoint d) b))) as [p,r] with [hd,c,f,g,x,y,e]
  · exact p
  · have z := size_nil y r
    have u := square_zero x (collapse e z)
    exact .botE _ (g.impE (.andI (cancel_natural hd c u) (cancel_natural hd f z)))

theorem equation (h : Γ ⊢[PRAAx] conic a b)
    (x : Γ ⊢[PRAAx] isIntCell (qmul (naturalPoint d) a))
    (y : Γ ⊢[PRAAx] isIntCell (qmul (naturalPoint d) b)) :
    let X := qmul (naturalPoint d) a
    let Y := qmul (naturalPoint d) b
    Γ ⊢[PRAAx] normEq d (size (trace X Y)) (size Y) :=
  norm_read (isIntCell_qadd (isIntCell_qadd x x) y) y
    ((complete (clear_eq (naturalPoint d) h)).eqTrans (qmul_congr (natural_point_mul _ _) (.eqRefl _)))

#print axioms cancel_natural
#print axioms positive_y
#print axioms equation

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith.Binary
