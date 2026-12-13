import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitSmithSlimBases

/-! Changing the residual input basis in a realified CM matrix
changes each coefficient matrix by the same right multiplication. -/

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

open SpreadCodedTraceFamily (rightMap_kron kron_same_of_same omegaBlock_canonical
  codedRealify_block10 codedRealify_block00)

theorem lift_right (A L u : PTm n) (g : Γ ⊢[PRAAx] canonicalCells X two two) :
    let N := two*u
    Γ ⊢[PRAAx] same (rightMap (kron X A two two u u) (doubled L u) N N N)
      (kron X (rightMap A L u u u) two two u u) N N :=
  chain (rightMap_kron _ _ _ _ _ _)
    (kron_same_of_same (rightMap_id_right _ _ _ g) (same_refl _ _ _))

theorem lift_cm (L : PTm n)
    (h : Γ ⊢[PRAAx] same X (codedRealify A B u) (two*u) (two*u)) :
    let N := two*u
    Γ ⊢[PRAAx] same (rightMap X (doubled L u) N N N)
      (codedRealify (rightMap A L u u u) (rightMap B L u u u) u) N N :=
  chain (post _ _ h) (chain (rightMap_add_left _ _ _ _ _ _)
    (matAdd_congr (lift_right A L u (matId_canonical _)) (lift_right B L u omegaBlock_canonical)))

theorem lift_at (L : PTm n)
    (h : Γ ⊢[PRAAx] same X (codedRealify A B u) (two*u) (two*u))
    (hi : Γ ⊢[PRAAx] lt i u) (hj : Γ ⊢[PRAAx] lt j u) :
    let N := two*u
    let Z := rightMap X (doubled L u) N N N
    Γ ⊢[PRAAx] cell Z i j ≐ cell (rightMap A L u u u) i j ⋏
      cell Z (u+i) j ≐ cell (rightMap B L u u u) i j := by
  have d := lift_cm L h
  have t : Γ ⊢[PRAAx] lt j (two*u) := by ipra_le! with [hj]
  have v : Γ ⊢[PRAAx] lt i (two*u) := by ipra_le! with [hi]
  have w : Γ ⊢[PRAAx] lt (u+i) (two*u) := by ipra_le! with [hi]
  exact .andI ((read d v t).eqTrans (codedRealify_block00 (rightMap_canonical _ _ _ _ _) hi hj))
    ((read d w t).eqTrans (codedRealify_block10 (rightMap_canonical _ _ _ _ _) hi hj))

#print axioms lift_right
#print axioms lift_cm
#print axioms lift_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith.Slim
