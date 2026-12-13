import IPRADerivations.Analysis.LinearAlgebra.Determinants.GaussianScalarDeterminantDeficiency
import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianRationalSquareInverse
import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianRationalTransposeRank
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeBlocksEndpoint

/-! Compute both inverse equations for a nonsingular square lattice
basis. This uses the same table on both sides, including after the
conversion from scalar products to right maps. -/

set_option autoImplicit false
set_option maxHeartbeats 410000
set_option maxRecDepth 7100

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeBlocks

open_ipra exports
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalFiberVandermonde (table table_lookup)
open GaussianRationalRightMapRank (rightMap right_map_cell subst_rightMap)
open Primes (prime)
open SpreadCodedPAdicIntegrality (matIntegral matDivisible matDivisibleRow matDivisible_at
  matIntegral_rightMap subst_matIntegral subst_matDivisible qDivisible qDivisible_congr)
open SpreadMatrixTrace (same row read chain flip pre post assoc subst_same)
open GaussianRationalHorner (qzero)
open SpreadCodedMatrixAlgebra (matId matId_at subst_matId)
open SpreadCodedPAdicIntegrality (matIntegral_matId matDivisible_of_same)
open GaussianRationalMatrixFiniteSums (matrixProduct product_lookup subst_matrixProduct)
open GaussianScalarIdentityDeterminant (identityEntries subst_identityEntries identity_entry_at)
open GaussianRationalSquareInverse (left_identity right_identity)
open GaussianRationalTransposeRank (full)
open GaussianRationalRowElimination (shape subst_shape)
open GaussianScalarDeterminant (scalarDet subst_scalarDet)
open GaussianScalarDeterminantDeficiency (full_rank_of_nonzero)
open TerminalLatticePolynomial (inversePair exactTraces annihilator adjusted subst_adjusted)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def dual (B s : PTm n) := GaussianRationalSquareInverse.table B s
ipra_subst dual [GaussianRationalSquareInverse.subst_table]

theorem identity_map (A B s : PTm n)
    (h : Γ ⊢[PRAAx] identityEntries (matrixProduct A B s) s) :
    Γ ⊢[PRAAx] same (rightMap A B s s s) (matId s) s s := by
  unfold same row
  ipra_enter [hi,hj] with [h] using [subst_rightMap,subst_matId,subst_identityEntries,subst_matrixProduct]
  exact (right_map_cell _ _ _ _ _ _ _ hi hj).eqTrans ((product_lookup _ _ _ _ _ hi hj).eqSymm.eqTrans
    ((identity_entry_at _ _ _ _ h hi hj).eqTrans (matId_at _ _ _ hi hj).eqSymm))

theorem inverse (B s : PTm n) (h : Γ ⊢[PRAAx] shape B s s)
    (e : Γ ⊢[PRAAx] neg (scalarDet B s ≐ qzero)) :
    Γ ⊢[PRAAx] inversePair (dual B s) B s s := by
  have r := full_rank_of_nonzero B s h e
  have t := full B s h r
  exact .andI (identity_map _ _ _ (left_identity _ _ h r t)) (identity_map _ _ _ (right_identity _ _ t))

#print axioms identity_map
#print axioms inverse

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeBlocks
