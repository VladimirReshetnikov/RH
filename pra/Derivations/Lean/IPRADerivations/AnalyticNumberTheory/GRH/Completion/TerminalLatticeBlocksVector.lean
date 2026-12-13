import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeBlocksFactors

/-! Store an r by r table as a single vector in column order.
The two fixed vectors for the trace test are the identity and
the functional selecting diagonal entries. -/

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

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def vectorBody : PTm 3 :=
  cell (fstT (var 2)) (rem (var 0) (sndT (var 2))) (quo (var 0) (sndT (var 2)))
private def rowBody : PTm 3 :=
  cell (matId (var 2)) (quo (var 1) (var 2)) (rem (var 1) (var 2))

def vector (A r : PTm n) := table vectorBody (r*r) one (pairT A r)
def diagonalRow (r : PTm n) := table rowBody one (r*r) r
def seed (r : PTm n) := vector (matId r) r

ipra_subst vector
ipra_subst diagonalRow
ipra_subst seed

theorem vector_at (A r i j : PTm n)
    (hi : Γ ⊢[PRAAx] lt i (r*r)) (hj : Γ ⊢[PRAAx] lt j one) :
    Γ ⊢[PRAAx] cell (vector A r) i j ≐ cell A (rem i r) (quo i r) := by
  refine (table_lookup vectorBody (r*r) one _ i j hi hj).eqTrans ?_
  ipra_eval [vectorBody,quo,rem]

theorem diagonal_at_index (r i j : PTm n)
    (hi : Γ ⊢[PRAAx] lt i one) (hj : Γ ⊢[PRAAx] lt j (r*r)) :
    Γ ⊢[PRAAx] cell (diagonalRow r) i j ≐ cell (matId r) (quo j r) (rem j r) := by
  refine (table_lookup rowBody one (r*r) _ i j hi hj).eqTrans ?_
  ipra_eval [rowBody,subst_matId,quo,rem]

theorem vector_pair (A r k t : PTm n) (hk : Γ ⊢[PRAAx] lt k r) (ht : Γ ⊢[PRAAx] lt t r) :
    Γ ⊢[PRAAx] cell (vector A r) (r*k+t) zero ≐ cell A t k := by
  have e := div_mod_unique_at (q := k) (Common.pos_of_one_le (le_trans (Common.one_le_succ _) ht))
    (.eqRefl _) ht
  refine (vector_at _ _ _ _ (offset_lt ht hk) (le_refl one)).eqTrans ?_
  ipra_rw [e.andE₁,e.andE₂] using [subst_cell]

theorem diagonal_pair (r k t : PTm n) (hk : Γ ⊢[PRAAx] lt k r) (ht : Γ ⊢[PRAAx] lt t r) :
    Γ ⊢[PRAAx] cell (diagonalRow r) zero (r*k+t) ≐ cell (matId r) k t := by
  have e := div_mod_unique_at (q := k) (Common.pos_of_one_le (le_trans (Common.one_le_succ _) ht))
    (.eqRefl _) ht
  refine (diagonal_at_index _ _ _ (le_refl one) (offset_lt ht hk)).eqTrans ?_
  ipra_rw [e.andE₁,e.andE₂] using [subst_cell]

theorem seed_integral (p r : PTm n) (hp : Γ ⊢[PRAAx] prime p) (hr : Γ ⊢[PRAAx] le one r) :
    Γ ⊢[PRAAx] matIntegral p (seed r) (r*r) one := by
  unfold matIntegral matDivisible matDivisibleRow
  ipra_enter [hi,hj] with [hp,hr] using [Fermat.subst_prime,subst_seed]
  ipra_scope [i,j] sh Δ
  exact qDivisible_congr _ _ (vector_at _ _ _ _ hi hj).eqSymm
    (matDivisible_at (matIntegral_matId _ _ hp) (inner i hr) (outer hr hi))

theorem row_integral (p r : PTm n) (hp : Γ ⊢[PRAAx] prime p) (hr : Γ ⊢[PRAAx] le one r) :
    Γ ⊢[PRAAx] matIntegral p (diagonalRow r) one (r*r) := by
  unfold matIntegral matDivisible matDivisibleRow
  ipra_enter [hi,hj] with [hp,hr] using [Fermat.subst_prime,subst_diagonalRow]
  ipra_scope [i,j] sh Δ
  exact qDivisible_congr _ _ (diagonal_at_index _ _ _ hi hj).eqSymm
    (matDivisible_at (matIntegral_matId _ _ hp) (outer hr hj) (inner j hr))

#print axioms vector_at
#print axioms diagonal_at_index
#print axioms vector_pair
#print axioms diagonal_pair
#print axioms seed_integral
#print axioms row_integral

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeBlocks
