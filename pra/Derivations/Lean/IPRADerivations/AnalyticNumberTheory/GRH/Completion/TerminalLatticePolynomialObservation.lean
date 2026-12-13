import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticePolynomialFrame

/-! Sum the ith rows of the basis operators. This defines the
trace observation without knowing any of the powers of the generator. -/

set_option autoImplicit false
set_option maxHeartbeats 410000
set_option maxRecDepth 7100

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticePolynomial

open_ipra exports
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalFiberVandermonde (table table_lookup)
open GaussianRationalRightMapRank (rightMap right_map_cell subst_rightMap)
open Primes (prime)
open SpreadCodedPAdicIntegrality (matIntegral matDivisible matDivisibleRow matDivisible_at
  matIntegral_rightMap subst_matIntegral subst_matDivisible qDivisible qDivisible_congr)
open SpreadMatrixTrace (same row read chain flip pre post assoc subst_same)
open SpreadCodedMatrixAlgebra (matId subst_matId rightMap_id_right_at rightMap_id_left_at same_refl)
open TerminalLatticeKrylov (orbit orbit_zero orbit_succ subst_orbit)
open SpreadCodedMatrixAlgebra (matAdd matAdd_at subst_matAdd matScale matScale_at subst_matScale
  matAdd_congr matScale_congr rightMap_add_left rightMap_add_right rightMap_scale_left rightMap_scale_right)
open GaussianRationalHorner (qzero qadd qmul)
open GaussianPolynomialMultiplicationMatrix (slot slot_range subst_slot)
open GaussianRationalSyntheticDivision (qmul_zero_left qmul_congr qadd_congr)
open GaussianRationalMatrixFiniteSums (scalarBody scalarData scalar_body_at subst_scalarData)
open GaussianRationalFiniteSum (sum subst_sum sum_zero sum_succ)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalSyntheticCoefficientValues (qmul_recode_right)
open TerminalLatticeKrylov (reversed subst_reversed back_at column_at only_zero)
open TerminalLatticeKrylov (agrees commutes certificate relation matchesTrace exact_near
  evaluate existsLocal provide charge)
open TerminalLatticeApprox (factor)
open TerminalIndexedDenominator (digits)
open SpreadCodedMatrixAlgebra (matScale_mul)
open RationalGaussianEmbedding (embed subst_embed)
open RationalRowSpanGaussianEmbedding (matrix subst_matrix)
open TerminalLatticeKrylov (col col_at col_product col_orbit subst_col
  reversed subst_reversed columns subst_columns reverse_product down subst_down
  follows subst_follows transition subst_transition top_power positive stages initial_vector)
open TerminalIndexedAction (action subst_action)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open SpreadCodedPAdicIntegrality (qIntegral_qone matIntegral_matId qDivisible_congr)
open GaussianRationalSyntheticDivision (qone)
open GaussianRationalFiberVandermonde (subst_table)
open SpreadMatrixTrace (tr subst_tr diagonal_at)
open SpreadCodedMatrixAlgebra (rightMap_canonical canonical_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def coordinateBody : PTm 3 := cell (entry (var 2) (var 0)) (var 0) (var 1)
def coordinates (E r : PTm n) := table coordinateBody r r E
def ones (r : PTm n) := table qone one r zero
def observation (E r : PTm n) := rightMap (ones r) (coordinates E r) one r r

ipra_subst coordinates
ipra_subst ones
ipra_subst observation

theorem coordinate_at (E r i j : PTm n) (hi : Γ ⊢[PRAAx] lt i r) (hj : Γ ⊢[PRAAx] lt j r) :
    Γ ⊢[PRAAx] cell (coordinates E r) i j ≐ cell (entry E i) i j := by
  refine (table_lookup coordinateBody r r E i j hi hj).eqTrans ?_
  ipra_eval [coordinateBody]

theorem ones_at (r i j : PTm n) (hi : Γ ⊢[PRAAx] lt i one) (hj : Γ ⊢[PRAAx] lt j r) :
    Γ ⊢[PRAAx] cell (ones r) i j ≐ qone := by
  refine (table_lookup qone one r zero i j hi hj).eqTrans ?_
  ipra_eval [GaussianRationalSyntheticDivision.qone]

def integralBasis (p E r : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift r) ⟶ matIntegral (Syn.shift p) (entry (Syn.shift E) (var 0))
    (Syn.shift r) (Syn.shift r))

ipra_subst integralBasis [Syn.subst_shift,Syn.shift_subst]

theorem integral_at {p E r i : PTm n} (h : Γ ⊢[PRAAx] integralBasis p E r)
    (hi : Γ ⊢[PRAAx] lt i r) : Γ ⊢[PRAAx] matIntegral p (entry E i) r r := by
  ipra_elim h at i with [hi] using [integralBasis,subst_matIntegral,subst_entry]

theorem observation_integral (p E r : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] integralBasis p E r) :
    Γ ⊢[PRAAx] matIntegral p (observation E r) one r := by
  refine matIntegral_rightMap hp ?_ ?_
  · unfold matIntegral matDivisible matDivisibleRow
    ipra_enter [hi,hj] with [hp] using [Fermat.subst_prime,subst_ones]
    exact qDivisible_congr _ _ (ones_at _ _ _ hi hj).eqSymm (qIntegral_qone _ hp)
  · unfold matIntegral matDivisible matDivisibleRow
    ipra_enter [hi,hj] with [h] using [subst_integralBasis,subst_coordinates]
    exact qDivisible_congr _ _ (coordinate_at _ _ _ _ hi hj).eqSymm
      (matDivisible_at (integral_at h hi) hi hj)

#print axioms coordinate_at
#print axioms ones_at
#print axioms integral_at
#print axioms observation_integral

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticePolynomial
