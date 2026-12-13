import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitSmithBinaryScalar

/-! A square of an integral coefficient is the natural square of its magnitude. -/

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

open LeanProofs.IPRA.Foundations.GapDecision (zabs_sq)
open SourceCoefficientReductionSignedScalar (signed_mul signed_congr)
open Ternary (numOf)
open Slim (size size_natural size_mul size_congr size_zero size_nil)
open SpreadNeighborCoefficientCount (natural_signed)

theorem square (h : Γ ⊢[PRAAx] isIntCell X) :
    Γ ⊢[PRAAx] qmul X X ≐ naturalPoint (size X * size X) := by
  have d := eq_signed_of_isIntCell h
  have a : Γ ⊢[PRAAx] ZT.eq (numOf X * numOf X) (ZT.ofNat (size X * size X)) := by
    apply ZT.derive
    rw [ZT.toZ_mul, ZT.toZ_ofNat]
    exact (zabs_sq _).symm
  exact (qmul_congr d d).eqTrans ((signed_mul _ _ _ _).eqTrans
    ((signed_congr a).eqTrans (natural_signed _).eqSymm))

theorem square_zero (h : Γ ⊢[PRAAx] isIntCell X) (d : Γ ⊢[PRAAx] qmul X X ≐ qzero) :
    Γ ⊢[PRAAx] X ≐ qzero := by
  have t := (size_mul h h).eqSymm.eqTrans ((size_congr d).eqTrans size_zero)
  exact size_nil h (Common.le_of_sq_le (le_congr (.eqRefl _) (t.eqTrans (by ipra_ring)) (le_refl _)))

theorem norm_read (x : Γ ⊢[PRAAx] isIntCell X) (y : Γ ⊢[PRAAx] isIntCell Y)
    (h : Γ ⊢[PRAAx] qadd (qmul X X) (qmul (naturalPoint (num 9239)) (qmul Y Y)) ≐
      qmul (naturalPoint d) (qsub qzero Y)) :
    Γ ⊢[PRAAx] size X * size X + num 9239 * (size Y * size Y) ≐ d * size Y := by
  have g := (qadd_congr (square x) ((qmul_congr (.eqRefl _) (square y)).eqTrans
    (natural_point_mul (num 9239) _))).eqTrans (natural_point_add _ _)
  have t : Γ ⊢[PRAAx] size (qsub qzero Y) ≐ size Y := by
    have c : Γ ⊢[PRAAx] qmul (qsub qzero Y) (qsub qzero Y) ≐ qmul Y Y := by ipra_gauss_eq
    have u : Γ ⊢[PRAAx] isIntCell (qsub qzero Y) := isIntCell_qadd isIntCell_qzero (isIntCell_qnegative y)
    have v := (size_mul u u).eqSymm.eqTrans ((size_congr c).eqTrans (size_mul y y))
    exact le_antisymm (Common.le_of_sq_le (le_congr (.eqRefl _) v (le_refl _)))
      (Common.le_of_sq_le (le_congr v (.eqRefl _) (le_refl _)))
  exact (size_natural _).eqSymm.eqTrans ((size_congr (g.eqSymm.eqTrans h)).eqTrans
    ((size_mul (isIntCell_natural _) (isIntCell_qadd isIntCell_qzero (isIntCell_qnegative y))).eqTrans
      (congrMul (size_natural _) t)))

#print axioms square
#print axioms square_zero
#print axioms norm_read

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith.Binary
