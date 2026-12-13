import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticePolynomialObservation

/-! On every generator power the observation gives the ordinary
matrix trace. No separate comparison between the two trace programs
is required once the basis operators are supplied. -/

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
open TerminalLatticeKrylov (sample subst_sample subst_matchesTrace)
open GaussianRationalMetric (qsub subst_qsub)
open GaussianRationalSyntheticDivision (qsub_congr)
open TerminalTraceRecovery (trace subst_trace)
open SpreadCodedPAdicIntegrality (subst_qDivisible)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem coordinate_product (E b r i : PTm n) (hi : Γ ⊢[PRAAx] lt i r) :
    Γ ⊢[PRAAx] cell (rightMap (coordinates E r) b r r one) i zero ≐
      cell (rightMap (entry E i) b r r one) i zero := by
  refine (right_map_cell _ _ _ _ _ _ _ hi (le_refl one)).eqTrans
    (Prf.eqTrans ?_ (right_map_cell _ _ _ _ _ _ _ hi (le_refl one)).eqSymm)
  unfold GaussianRationalMatrixFiniteSums.scalarDot
  ipra_qsum_congr [hj] with [hi] using [subst_coordinates,subst_scalarData,subst_entry]
  exact (scalar_body_at _ _ _ _ _).eqTrans ((qmul_congr (coordinate_at _ _ _ _ hi hj) (.eqRefl _)).eqTrans
    (scalar_body_at _ _ _ _ _).eqSymm)

theorem diagonal_value (U b E r i j : PTm n) (hi : Γ ⊢[PRAAx] lt i r)
    (h : Γ ⊢[PRAAx] frame U b E r) :
    Γ ⊢[PRAAx] cell (rightMap (coordinates E r) (orbit U b r j) r r one) i zero ≐
      cell (power U r j) i i :=
  (coordinate_product _ _ _ _ hi).eqTrans ((read (frame_power _ _ _ _ _ _ hi h) hi (le_refl one)).eqTrans
    (col_at _ _ _ _ _ hi (le_refl one)))

theorem sample_trace (U b E r j : PTm n) (h : Γ ⊢[PRAAx] frame U b E r) :
    Γ ⊢[PRAAx] sample U (observation E r) b r j ≐ tr (power U r j) r := by
  refine (read (assoc _ _ _ _ _ _ _) (le_refl one) (le_refl one)).eqTrans
    ((right_map_cell _ _ _ _ _ _ _ (le_refl one) (le_refl one)).eqTrans ?_)
  unfold GaussianRationalMatrixFiniteSums.scalarDot tr
  ipra_qsum_congr [hi] with [h] using [subst_ones,subst_coordinates,subst_rightMap,subst_orbit,
    subst_power,subst_scalarData,subst_frame]
  ipra_scope i sh Δ shifting [U,b,E,r,j]
  rw [diagonal_at]
  have hc := canonical_at (rightMap_canonical (Γ := Δ) (coordinates E' r') (orbit U' b' r' j') r' r' one)
    hi (le_refl one)
  refine (scalar_body_at _ _ _ _ _).eqTrans ((qmul_congr (ones_at _ _ _ (le_refl one) hi) (.eqRefl _)).eqTrans ?_)
  exact (qmul_commutative _ _).eqTrans ((GaussianReciprocalHorner.qmul_one_right _ hc).eqTrans
    (diagonal_value _ _ _ _ _ _ hi h))

#print axioms coordinate_product
#print axioms diagonal_value
#print axioms sample_trace

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticePolynomial
