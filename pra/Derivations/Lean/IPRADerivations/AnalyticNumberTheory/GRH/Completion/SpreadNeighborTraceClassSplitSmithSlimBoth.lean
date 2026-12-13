import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitSmithSlimPacket

/-! In a pair of binary columns with integral imaginary coefficient,
integrality of the second forces integrality of the first. -/

set_option autoImplicit false
set_option maxHeartbeats 480000
set_option maxRecDepth 6500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith.Slim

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
open LeanProofs.IPRA.Foundations.GapDecision (zabs zabs_congr zabs_ofNat zabs_mul zabs_scale zabs_tri zabs_neg subst_zabs)
open LeanProofs.IPRA.Foundations.BoundedSyntax (BFm)
open SourceCoefficientReductionSignedScalar (signed signed_add signed_mul signed_neg signed_congr signed_zero signed_one subst_signed)
open SpreadNeighborDeterminantDivisor (signed_balance)
open RationalSupMetric (numeratorOf subst_numeratorOf)
open Ternary (numOf subst_numOf)
open GaussianRationalNaturalScale (natural_point_zero)
open GaussianRationalHorner (subst_qzero)
open GaussianRationalSyntheticDivision (subst_qone qone_canonical)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianReciprocalHorner (qmul_one_right)
open GaussianRationalLagrangeCardinals (delta_equal delta_unequal)
open GaussianRationalFiberVandermonde (delta subst_delta)
open Denominator (prime_pos first_place second_place)





open Denominator (primitive remove_add)

theorem real_frame_at (y : Γ ⊢[PRAAx] integerCells Y two)
    (z : Γ ⊢[PRAAx] same Z (matAdd (kron X A two two u u) (kron Y B two two u u)
      (two*u) (two*u)) (two*u) (two*u))
    (b : Γ ⊢[PRAAx] column B u j) (v : Γ ⊢[PRAAx] column Z (two*u) (u*one+j))
    (ha : Γ ⊢[PRAAx] lt a two) (hi : Γ ⊢[PRAAx] lt i u) (hj : Γ ⊢[PRAAx] lt j u) :
    Γ ⊢[PRAAx] isIntCell (qmul (cell X a one) (cell A i j)) := by
  have t : Γ ⊢[PRAAx] lt one two := SpreadNeighborSplitChart.hi
  have r := flat_lt ha hi
  have c := flat_lt t hj
  have d := (read z r c).eqTrans (matAdd_at _ _ _ _ _ _ r c)
  have g := remove_add (canonical_at (SpreadCodedShellBounds.kron_canonical _ _ _ _ _ _) r c)
    (column_kron_at y b hj t r) (isIntCell_congr d (column_at v r))
  exact isIntCell_congr (isKron_read (kron_isKron _ _ _ _ _ _) ha hi t hj) g

theorem real_column (y : Γ ⊢[PRAAx] integerCells Y two) (c : Γ ⊢[PRAAx] canonicalCells A u u)
    (z : Γ ⊢[PRAAx] same Z (matAdd (kron (frame x w) A two two u u) (kron Y B two two u u)
      (two*u) (two*u)) (two*u) (two*u))
    (b : Γ ⊢[PRAAx] column B u j) (v : Γ ⊢[PRAAx] column Z (two*u) (u*one+j))
    (hj : Γ ⊢[PRAAx] lt j u) :
    Γ ⊢[PRAAx] column A u j := by
  unfold column
  ipra_enter [hi] with [y,c,z,b,v,hj] using [subst_integerCells,subst_canonicalCells,subst_same,
    subst_column,subst_matAdd,subst_frame,subst_four,subst_kron,subst_isIntCell,subst_cell]
  exact primitive _ _ (canonical_at c hi hj)
    (isIntCell_congr (qmul_congr (four01 _ _ _ _) (.eqRefl _)) (real_frame_at y z b v lo hi hj))
    (isIntCell_congr (qmul_congr (four11 _ _ _ _) (.eqRefl _))
      (real_frame_at y z b v SpreadNeighborSplitChart.hi hi hj))

theorem first_column (x : Γ ⊢[PRAAx] integerCells X two) (y : Γ ⊢[PRAAx] integerCells Y two)
    (z : Γ ⊢[PRAAx] same Z (matAdd (kron X A two two u u) (kron Y B two two u u)
      (two*u) (two*u)) (two*u) (two*u))
    (a : Γ ⊢[PRAAx] column A u j) (b : Γ ⊢[PRAAx] column B u j) (hj : Γ ⊢[PRAAx] lt j u) :
    Γ ⊢[PRAAx] column Z (two*u) j := by
  have d : Γ ⊢[PRAAx] u*zero+j ≐ j := by ipra_ring
  have v := flat_lt lo hj
  have t : Γ ⊢[PRAAx] column Z (two*u) (u*zero+j) := by
    unfold column
    ipra_enter [hi] with [x,y,z,a,b,hj,v] using [subst_integerCells,subst_same,subst_matAdd,
      subst_kron,subst_column,subst_isIntCell,subst_cell]
    exact isIntCell_congr ((read z hi v).eqTrans (matAdd_at _ _ _ _ _ _ hi v)).eqSymm
      (isIntCell_qadd (column_kron_at x a hj lo hi) (column_kron_at y b hj lo hi))
  ipra_rw [d] at t using [subst_column]
  exact t

#print axioms real_frame_at
#print axioms real_column
#print axioms first_column

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith.Slim
