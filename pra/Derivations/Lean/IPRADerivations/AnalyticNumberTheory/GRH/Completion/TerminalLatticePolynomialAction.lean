import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticePolynomialEntry

/-! Polynomial evaluation as a matrix and as a single orbit give
the same action, with no integrality or separability assumptions. -/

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

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem partial_entry (U b B r m i k : PTm n)
    (hi : Γ ⊢[PRAAx] lt i r) (hk : Γ ⊢[PRAAx] le k m) :
    Γ ⊢[PRAAx] cell (rightMap (accum U B r m k) b r r one) i zero ≐
      sum scalarBody k (data U b B r m i) := by
  ipra_binduct_upto k using [subst_cell,subst_rightMap,subst_accum,
    GaussianRationalFiniteSum.subst_sum,subst_data]
  · exact first_entry _ _ _ _ _ _ hi
  · ipra_step [ih,hj] with [hi,hk] using [subst_cell,subst_rightMap,subst_accum,
      GaussianRationalFiniteSum.subst_sum,subst_data]
    ipra_rw [accum_succ] using [subst_cell,subst_rightMap]
    refine (read (rightMap_add_left _ _ _ _ _ _) hi (le_refl one)).eqTrans
      ((matAdd_at _ _ _ _ _ _ hi (le_refl one)).eqTrans ?_)
    exact (qadd_congr ih (term_entry _ _ _ _ _ _ _ hi (le_trans hj hk))).eqTrans
      (GaussianRationalFiniteSum.sum_succ _ _ _).eqSymm

theorem polynomial_on (U b B r m : PTm n) :
    Γ ⊢[PRAAx] same (rightMap (polynomial U B r m) b r r one)
      (rightMap (reversed U b r m) B r m one) r one := by
  unfold same row
  ipra_enter [hi,ht] using [subst_rightMap,subst_polynomial,subst_reversed]
  ipra_rw [only_zero _ ht] using [subst_cell]
  exact (partial_entry _ _ _ _ _ _ _ hi (le_refl _)).eqTrans
    (right_map_cell _ _ _ _ _ _ _ hi (le_refl one)).eqSymm

#print axioms partial_entry
#print axioms polynomial_on

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticePolynomial
