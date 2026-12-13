import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticePolynomialOperator

/-! For exact evaluation in a local algebra it suffices that the
defining polynomial vanish on the chosen vector. The shift columns
of the companion carry this relation to the entire orbit. -/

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

variable {n : ℕ} {Γ : List (Fm PTm n)}

def root (F U b r m : PTm n) :=
  same (rightMap (reversed U b r m) (col (transition F m) m zero) r m one)
    (orbit U b r m) r one

ipra_subst root

theorem column_step (F U b r m j : PTm n) (hm : Γ ⊢[PRAAx] le one m)
    (h : Γ ⊢[PRAAx] root F U b r m) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] same
      (col (rightMap (reversed U b r m) (transition F m) r m m) r j)
      (col (rightMap U (reversed U b r m) r r m) r j) r one := by
  ipra_rcases zero_or_succ j as z | z with [h,hm,hj]
  · ipra_rw [z] using [subst_same,subst_col]
    exact chain (col_product _ _ _ _ _ _ hm) (chain h (flip (top_power _ _ _ _ hm)))
  · ipra_rw [z] using [subst_same,subst_col]
    exact positive _ _ _ _ _ _ (lt_congr z (.eqRefl _) hj)

theorem intertwine (F U b r m : PTm n) (hm : Γ ⊢[PRAAx] le one m)
    (h : Γ ⊢[PRAAx] root F U b r m) :
    Γ ⊢[PRAAx] same (rightMap (reversed U b r m) (transition F m) r m m)
      (rightMap U (reversed U b r m) r r m) r m := by
  unfold same row
  ipra_enter [hi,hj] with [hm,h] using [subst_root,subst_rightMap,subst_reversed,subst_transition]
  have a := read (column_step _ _ _ _ _ _ hm h hj) hi (le_refl one)
  exact (col_at _ _ _ _ _ hi (le_refl one)).eqSymm.eqTrans
    (a.eqTrans (col_at _ _ _ _ _ hi (le_refl one)))

#print axioms column_step
#print axioms intertwine

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticePolynomial
