import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitSmithSlimPacket

/-! Integral columns descend through the source isometry when both
its inverse and the inverse source chart are integral. -/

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





open Denominator (cancel_front)

theorem backwards (u : Γ ⊢[PRAAx] same (rightMap U A N N N) (matId N) N N)
    (y : Γ ⊢[PRAAx] same (rightMap Y X N N N) (matId N) N N)
    (b : Γ ⊢[PRAAx] canonicalCells B N N)
    (g : Γ ⊢[PRAAx] integerCells U N)
    (f : Γ ⊢[PRAAx] integerCells Y N)
    (hj : Γ ⊢[PRAAx] lt j N)
    (h : Γ ⊢[PRAAx] column (rightMap (clearMap (transport A X B N) one N) V N N N) N j) :
    Γ ⊢[PRAAx] column (rightMap B V N N N) N j := by
  let M := transport A X B N
  have ca : Γ ⊢[PRAAx] canonicalCells M N N := rightMap_canonical _ _ _ _ _
  have t : Γ ⊢[PRAAx] same (clearMap M one N) M N N :=
    chain (matScale_congr natural_point_one (same_refl _ _ _)) (matScale_one _ _ _ ca)
  have e := chain (pre U N t) (cancel_front u (rightMap_canonical X B N N N))
  have r := chain (pre Y N e) (cancel_front y b)
  have d := chain (assoc Y U (clearMap M one N) N N N N) r
  have v := chain (flip (assoc (rightMap Y U N N N) (clearMap M one N) V N N N N)) (post V N d)
  exact column_copy (flip v) (column_product (integerCells_rightMap f g) h hj) hj

#print axioms backwards

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith.Slim
