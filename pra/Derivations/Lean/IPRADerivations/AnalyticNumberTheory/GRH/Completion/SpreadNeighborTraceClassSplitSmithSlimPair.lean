import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitSmithSlimBoth

/-! A basis-aligned CM transport has an integral first column at j
when its second column and the jth imaginary direction are integral. -/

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



open SpreadCodedTraceFamily (codedRealify integerCells_codedRealify omegaBlock integerCells_omegaBlock
  unrealify0 unrealify1 unrealify0_canonical unrealify1_canonical unrealify1_integer)

open SpreadCodedTraceFamily (rightMap_kron kron_same_of_same)

theorem aligned (L : PTm n) (f : Γ ⊢[PRAAx] canonicalCells F two two)
    (h : Γ ⊢[PRAAx] same X (codedRealify A B u) (two*u) (two*u)) :
    let N := two*u
    Γ ⊢[PRAAx] same (rightMap X (kron F L two two u u) N N N)
      (matAdd (kron F (rightMap A L u u u) two two u u)
        (kron (rightMap omegaBlock F two two two) (rightMap B L u u u) two two u u) N N) N N := by
  have t := chain (rightMap_kron (Γ := Γ) (matId two) A F L two u)
    (kron_same_of_same (rightMap_id_left _ _ _ f) (same_refl _ _ _))
  exact chain (post _ _ h) (chain (rightMap_add_left _ _ _ _ _ _)
    (matAdd_congr t (rightMap_kron _ _ _ _ _ _)))

theorem aligned_column (x w : PTm n) (h : Γ ⊢[PRAAx] same X (codedRealify A B u) (two*u) (two*u))
    (hj : Γ ⊢[PRAAx] lt j u)
    (b : Γ ⊢[PRAAx] column (rightMap B L u u u) u j)
    (v : Γ ⊢[PRAAx] column (rightMap X (kron (frame x w) L two two u u) (two*u) (two*u) (two*u))
      (two*u) (u*one+j)) :
    Γ ⊢[PRAAx] column (rightMap X (kron (frame x w) L two two u u) (two*u) (two*u) (two*u))
      (two*u) j := by
  have f : Γ ⊢[PRAAx] integerCells (frame x w) two := four_integer _ _ _ _
  have y := integerCells_rightMap integerCells_omegaBlock f
  have z := aligned L (integer_canonical f) h
  have a := real_column y (rightMap_canonical _ _ _ _ _) z b v hj
  exact first_column f y z a b hj

#print axioms aligned
#print axioms aligned_column

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith.Slim
