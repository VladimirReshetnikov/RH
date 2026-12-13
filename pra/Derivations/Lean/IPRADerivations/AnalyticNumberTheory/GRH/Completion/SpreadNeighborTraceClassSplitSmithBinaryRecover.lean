import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitSmithBinaryFlat

/-! After composition, one primitive frame column forbids the extra denominator. -/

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

open Denominator (primitive scalar_dvd not_unit natural_canonical)
open Slim (column)
open GaussianRationalHorner (ofGaussian_canonical)

theorem recover (x w : PTm n) (hq : Γ ⊢[PRAAx] prime q)
    (g : Γ ⊢[PRAAx] integralRow G u i (ofGaussian oneCode q))
    (f : Γ ⊢[PRAAx] flat H u i) (hi : Γ ⊢[PRAAx] lt i u)
    (v : Γ ⊢[PRAAx] column Z (two*u) (u*one+i))
    (h : Γ ⊢[PRAAx] same (rightMap (codedRealify G H u) Z (two*u) (two*u) (two*u))
      (kron (frame x w) (matId u) two two u u) (two*u) (two*u)) :
    Γ ⊢[PRAAx] Fm.bot := by
  let d := ofGaussian (oneCode : PTm n) q
  have t : Γ ⊢[PRAAx] lt one two := SpreadNeighborSplitChart.hi
  have r (a : PTm n) (ha : Γ ⊢[PRAAx] lt a two) :
      Γ ⊢[PRAAx] isIntCell (qmul (cell (frame x w) a one) d) := by
    have z := integral_pair (pair_row g f ha hi) v (flat_lt ha hi) (flat_lt t hi)
    have e := isKron_read (kron_isKron (Γ := Γ) (frame x w) (matId u) two two u u) ha hi t hi
    have m := e.eqTrans ((qmul_congr (.eqRefl _) ((matId_at _ _ _ hi hi).eqTrans
      (delta_equal _ _ (.eqRefl _)))).eqTrans
      (qmul_one_right _ (canonical_at (integer_canonical (four_integer _ _ _ _)) ha t)))
    exact isIntCell_congr ((qmul_congr (.eqRefl _) ((read h (flat_lt ha hi) (flat_lt t hi)).eqTrans m)).eqTrans
      (qmul_commutative _ _)) z
  have c := ofGaussian_canonical (Γ := Γ) oneCode q (prime_pos hq)
  have b := primitive x w c (isIntCell_congr (qmul_congr (four01 _ _ _ _) (.eqRefl _)) (r zero lo))
    (isIntCell_congr (qmul_congr (four11 _ _ _ _) (.eqRefl _)) (r one t))
  have a := (qmul_congr (Γ := Γ) natural_point_one (.eqRefl d)).eqTrans
    ((qmul_commutative _ _).eqTrans (qmul_one_right _ c))
  exact (not_unit hq).impE (scalar_dvd (prime_pos hq) (isIntCell_congr a.eqSymm b))

#print axioms recover

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith.Binary
