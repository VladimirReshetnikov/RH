import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitCubeSigns
import IPRADerivations.Analysis.LinearAlgebra.Determinants.SpecialMatrices.GaussianScalarIdentityDeterminant

/-! The determinant of the tensor frame has unit norm at every rank. -/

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

open GaussianRationalHorner (qmul subst_qmul)
open GaussianRationalSyntheticDivision (qmul_congr)
open SpreadCodedKroneckerDeterminant
open SpreadCodedTowerHenselSeed (rightMap_same_matrixProduct)
open SpreadOrthogonalProjector (adjoint adjoint_at subst_adjoint)
open SpreadMatrixTrace (same read chain pre post flip subst_same)
variable {A B C D X Y m u : PTm n}

open SpreadCodedSplitNeighborDeterminant (scalarDet_rightMap scalarDet_of_same)
open GaussianScalarIdentityDeterminant (identity_det)
open GaussianRationalConjugation (point point_congr)
open GaussianRationalSyntheticDivision (qone)
open GaussianScalarDeterminant (scalarDet)

theorem integral_unit (a : Γ ⊢[PRAAx] integerCells A m) (b : Γ ⊢[PRAAx] integerCells B m)
    (inv : Γ ⊢[PRAAx] same (rightMap A B m m m) (matId m) m m) :
    Γ ⊢[PRAAx] qmul (point (scalarDet A m)) (scalarDet A m) ≐ qone := by
  have u := scalarDet_integer a
  have v := scalarDet_integer b
  have e := (scalarDet_rightMap A B m (Γ := Γ)).eqSymm.eqTrans
    ((scalarDet_of_same _ _ _ inv).eqTrans (identity_det m))
  have s := signed_unit ((qmul_congr u v).eqSymm.eqTrans e)
  ipra_rcases s as h | h with [u]
  · have p := u.eqTrans h
    refine (qmul_congr (point_congr p) p).eqTrans ?_
    ipra_gauss_eq
  · have p := u.eqTrans h
    refine (qmul_congr (point_congr p) p).eqTrans ?_
    ipra_gauss_eq

theorem frame_unit (x w u : PTm n) :
    let U := expand (frame x w) two u
    let D := scalarDet U (two*u)
    Γ ⊢[PRAAx] qmul (point D) D ≐ qone :=
  let h := expanded_frame (Γ := Γ) x w u
  integral_unit h.andE₁ h.andE₂.andE₁ h.andE₂.andE₂

#print axioms frame_unit

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitChart
