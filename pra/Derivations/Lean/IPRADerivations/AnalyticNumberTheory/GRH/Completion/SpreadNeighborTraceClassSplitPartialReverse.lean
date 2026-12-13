import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitPartialTower
import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianRationalSquareInverse
import IPRADerivations.Analysis.LinearAlgebra.Determinants.GaussianScalarDeterminantDeficiency
import IPRADerivations.Analysis.RationalArithmetic.Fibers.GaussianRationalCurveFibers

/-! Reverse a square inverse after checking only its left product.
The determinant argument supplies computed rank and the canonical
left inverse. -/

set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 6000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitChart

open_ipra exports
open LeanProofs.IPRA.Algebra.CubeRootTwo (sg)
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Totatives (sg_lt sg_le)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalRightMapRank (rightMap right_map_cell subst_rightMap)
open SpreadNeighborTraceForm (pull subst_pull)
open SpreadCodedPAdicIntegrality
open SpreadCodedMatrixAlgebra
open SpreadCodedKroneckerDeterminant
open SpreadCodedLatticeGeometry (splitDiagVal splitDiagVal_lt splitDiagVal_mid splitDiagVal_tail subst_splitDiagVal)
open SpreadNeighborSplitWeak (fixed middle model modelRow supported subst_supported)
open SpreadOrthogonalProjector (adjoint adjoint_at subst_adjoint)
open SpreadMatrixTrace (same read chain pre post flip subst_same)
open RationalArithmetic (select select_zero select_one)
open GaussianRationalHorner (qmul subst_qmul)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianScalarColumnSelection (cell_congr)
variable {n : ℕ} {Γ : List (Fm PTm n)} {p q i j k u x y a b r m : PTm n}
variable {A B C D X Y : PTm n}

open GaussianRationalCurveFibers (gaussian_one_nonzero)
open GaussianRationalFiberVandermonde (table_scalar_shape)
open GaussianRationalMatrixFiniteSums (matrixProduct)
open GaussianRationalRowElimination (shape)
open GaussianRationalSquareInverse (left_of_two)
open GaussianRationalSyntheticDivision (qmul_zero_left)
open GaussianScalarDeterminantDeficiency (full_rank_of_nonzero)
open GaussianScalarDeterminantFullRank (left_inverse_entries)
open GaussianScalarDeterminantMultiplication (scalar_det_multiply)
open GaussianScalarIdentityDeterminant
  (identityEntries identityRow identity_entry_at identity_det_of_entries subst_identityEntries)
open SpreadCodedTowerHenselSeed (rightMap_same_matrixProduct)

private theorem is_identity (h : Γ ⊢[PRAAx] same A (matId m) m m) :
    Γ ⊢[PRAAx] identityEntries A m := by
  unfold identityEntries identityRow
  ipra_enter [hi,hj] with [h] using [subst_same]
  exact (read h hi hj).eqTrans (matId_at _ _ _ hi hj)

private theorem read_identity (h : Γ ⊢[PRAAx] identityEntries A m) :
    Γ ⊢[PRAAx] same A (matId m) m m := by
  unfold same SpreadMatrixTrace.row
  ipra_enter [hi,hj] with [h] using [subst_identityEntries,subst_matId]
  exact (identity_entry_at _ _ _ _ h hi hj).eqTrans (matId_at _ _ _ hi hj).eqSymm

theorem reverse_pair (ha : Γ ⊢[PRAAx] shape A m m)
    (h : Γ ⊢[PRAAx] same (rightMap A B m m m) (matId m) m m) :
    Γ ⊢[PRAAx] same (rightMap B A m m m) (matId m) m m := by
  have e := is_identity (chain (flip (rightMap_same_matrixProduct _ _ _)) h)
  have d := (identity_det_of_entries _ _ e).eqSymm.eqTrans (scalar_det_multiply _ _ _)
  have a := full_rank_of_nonzero A m ha (.impI (gaussian_one_nonzero.impE
    (d.wk.eqTrans ((qmul_congr Prf.hyp0 (.eqRefl _)).eqTrans (qmul_zero_left _)))))
  exact chain (rightMap_same_matrixProduct _ _ _)
    (read_identity (left_of_two _ _ _ _ (left_inverse_entries _ _ ha a) e))

theorem back_frame (x y : PTm n) :
    Γ ⊢[PRAAx] same (rightMap (back x y) (frame x y) two two two) (matId two) two two :=
  reverse_pair (table_scalar_shape _ _ _ _) (frame_inverse _ _)

#print axioms reverse_pair
#print axioms back_frame

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitChart
