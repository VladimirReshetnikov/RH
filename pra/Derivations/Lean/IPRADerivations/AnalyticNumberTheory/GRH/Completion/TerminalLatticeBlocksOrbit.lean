import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeBlocksMultiply

/-! A single orbit of the repeated generator, starting at the
vectorized identity, contains all entries of every matrix power. -/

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
open SpreadCodedMatrixAlgebra (matId subst_matId matId_at matId_canonical same_refl rightMap_id_left)
open SpreadCodedPAdicIntegrality (matIntegral_matId qDivisible_qmul matDivisible_congr_exp)
open GaussianRationalHorner (qmul qadd qzero subst_qmul)
open GaussianRationalFiberVandermonde (delta delta_canonical)
open GaussianRationalLagrangeCardinals (delta_equal delta_unequal)
open GaussianRationalSyntheticDivision (qone qzero_canonical qone_canonical qmul_congr qmul_zero_left
  qmul_zero_right qadd_congr)
open GaussianRationalPowerAlgebra (qmul_commutative commute_nested)
open GaussianReciprocalHorner (qmul_one_right)
open SpreadNeighborKronecker (kron subst_kron outer inner)
open SpreadNeighborTraceReduction (tensor_product)
open SpreadNeighborRepeatedColumns (offset_lt)
open GaussianRationalMatrixFiniteSums (scalarData scalarBody scalar_body_at subst_scalarData)
open GaussianRationalBlockSums (blockBody block_body_at sum_blocks)
open GaussianRationalFiniteProduct (offset_at)
open GaussianRationalFiniteSum (sum_multiply multiply_body_at)
open SpreadCodedMatrixAlgebra (canonicalCells canonical_at rightMap_id_right)
open SpreadMatrixTrace (tr subst_tr diagonal_at)
open GaussianVandermondeCompletionElimination (delta_symm)
open TerminalLatticePolynomial (power subst_power power_zero power_succ power_canonical)
open TerminalLatticeKrylov (only_zero orbit subst_orbit orbit_zero orbit_succ sample subst_sample)
open SpreadCodedMatrixAlgebra (rightMap_canonical)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem vector_product (A B r : PTm n) (hr : Γ ⊢[PRAAx] le one r) :
    Γ ⊢[PRAAx] same (rightMap (repeatMatrix A r) (vector B r) (r*r) (r*r) one)
      (vector (rightMap A B r r r) r) (r*r) one := by
  unfold same row
  ipra_enter [hi,hj] with [hr] using [subst_rightMap,subst_repeatMatrix,subst_vector]
  ipra_scope [i,j] sh Δ shifting [A,B,r]
  ipra_rw [only_zero _ hj] using [subst_cell]
  have c := rightMap_canonical (Γ := Δ) A' B' r' r' r'
  have a := read (rightMap_id_right _ _ _ c) (inner i hr) (outer hr hi)
  refine (right_map_cell _ _ _ _ _ _ _ hi (le_refl one)).eqTrans
    ((sum_blocks scalarBody _ _ _).eqTrans (Prf.eqTrans ?_ (vector_at _ _ _ _ hi (le_refl one)).eqSymm))
  refine Prf.eqTrans ?_ ((right_map_cell _ _ _ _ _ _ _ (inner i hr) (outer hr hi)).eqSymm.eqTrans a)
  apply GaussianRationalFiniteSum.sum_congr_bounded
  ipra_enter [hk] with [hr,hi] using [subst_repeatMatrix,subst_vector,subst_scalarData,
    subst_rightMap,subst_matId]
  exact block_entry _ _ _ _ _ hr hi hk

theorem full_orbit (U r j : PTm n) (hr : Γ ⊢[PRAAx] le one r) :
    Γ ⊢[PRAAx] same (orbit (repeatMatrix U r) (seed r) (r*r) j)
      (vector (power U r j) r) (r*r) one := by
  ipra_binduct_upto j using [subst_same,subst_orbit,subst_vector,subst_power]
  · ipra_rw [orbit_zero,power_zero] using [subst_same,subst_vector]
    exact same_refl _ _ _
  · ipra_step [ih,_hj] with [hr] using [subst_same,subst_orbit,subst_vector,subst_power,
      subst_repeatMatrix,subst_seed]
    ipra_rw [orbit_succ,power_succ] using [subst_same,subst_vector]
    exact chain (pre _ _ ih) (vector_product _ _ _ hr)

theorem power_sample (U r j : PTm n) (hr : Γ ⊢[PRAAx] le one r) :
    Γ ⊢[PRAAx] sample (repeatMatrix U r) (diagonalRow r) (seed r) (r*r) j ≐ tr (power U r j) r :=
  (read (pre (diagonalRow r) one (full_orbit U r j hr)) (le_refl one) (le_refl one)).eqTrans
    (trace_vector _ _ (power_canonical _ _ _))

#print axioms vector_product
#print axioms full_orbit
#print axioms power_sample

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeBlocks
