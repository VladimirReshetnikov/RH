import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeKrylovScale

/-! Away from column zero the companion has unit columns. On the
reversed orbit these automatically give the next power. -/

set_option autoImplicit false
set_option maxHeartbeats 410000
set_option maxRecDepth 7100

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeKrylov

open_ipra exports
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalFiberVandermonde (table table_lookup)
open GaussianRationalRightMapRank (rightMap right_map_cell subst_rightMap)
open Primes (prime)
open SpreadCodedPAdicIntegrality (matIntegral matDivisible matDivisibleRow matDivisible_at
  matIntegral_rightMap subst_matIntegral subst_matDivisible qDivisible qDivisible_congr)
open SpreadMatrixTrace (same row read chain flip pre post assoc subst_same)
open GaussianRationalMatrixFiniteSums (scalarBody scalarData scalar_body_at subst_scalarData)
open GaussianRationalSyntheticDivision (qmul_congr qsub_congr qadd_congr)
open GaussianRationalHorner (qmul qadd)
open GaussianRationalMetric (qsub subst_qsub)
open SpreadCodedMatrixAlgebra (matSub matSub_at subst_matSub)
open SpreadCodedMatrixAlgebra (matSub_congr same_refl rightMap_sub_left rightMap_sub_right)
open SpreadCodedPAdicIntegrality (matDivisible_of_same matDivisible_congr_exp matDivisible_rightMap)
open TerminalLatticeApprox (via_table)
open SpreadCodedPAdicIntegrality (subst_qDivisible)
open GaussianPolynomialMultiplicationMatrix (slot slot_range slot_complement stage)
open GaussianMonicCompanionAction (scalarCompanion column column_lookup
  multiplication_stage_succ multiplication_matrix_cell)
open GaussianPolynomialMonicCompanion (values monicValues)
open RationalBivariateGaussianEmbedding (embedded_row_shape)
open RationalGaussianEmbedding (embed scalarZero)
open RationalRowSpanGaussianEmbedding (matrix)
open TerminalIndexedAction (action subst_action)
open SpreadCodedMatrixAlgebra (matId matId_at subst_matId rightMap_id_right_at
  canonical_at canonical_of_same rightMap_canonical)
open GaussianMonicCompanionAction (companion_cell)
open GaussianTranslatedNonconstant (recode_eq)
open SpreadCodedPAdicIntegrality (qDivisible_qzero)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def reversed (U b r m : PTm n) := back (columns U b r m) r m
ipra_subst reversed

theorem reversed_col (U b r m j : PTm n) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] same (col (reversed U b r m) r j) (orbit U b r (slot m j)) r one := by
  refine chain ?_ (col_orbit _ _ _ _ _ (slot_range _ _ hj))
  unfold same row
  ipra_enter [hi,ht] with [hj] using [subst_col,subst_reversed,subst_columns,
    GaussianPolynomialMultiplicationMatrix.subst_slot]
  exact (col_at _ _ _ _ _ hi ht).eqTrans
    ((back_at _ _ _ _ _ hi hj).eqTrans (col_at _ _ _ _ _ hi ht).eqSymm)

theorem reversed_step (U b r m j : PTm n) (hj : Γ ⊢[PRAAx] lt (succ j) m) :
    Γ ⊢[PRAAx] same (col (reversed U b r m) r j)
      (rightMap U (col (reversed U b r m) r (succ j)) r r one) r one := by
  refine chain (reversed_col _ _ _ _ _ (le_trans (le_succ_self _) hj)) ?_
  have e : Γ ⊢[PRAAx] slot m j ≐ succ (slot m (succ j)) := Common.monus_succ_of_lt hj
  ipra_rw [e,orbit_succ] using [subst_same,subst_orbit]
  exact pre _ _ (flip (reversed_col _ _ _ _ _ hj))

open private coefficient_succ from
  IPRADerivations.Analysis.Polynomials.CompanionMatrices.GaussianMonicCompanionAction

theorem shifted_unit (F m j : PTm n) (hj : Γ ⊢[PRAAx] lt (succ j) m) :
    Γ ⊢[PRAAx] same (col (transition F m) m (succ j)) (col (matId m) m j) m one := by
  unfold same row
  ipra_enter [hi,ht] with [hj] using [subst_col,subst_transition,subst_matId]
  refine (col_at _ _ _ _ _ hi ht).eqTrans ((companion_cell _ _ _ _ hi hj).eqTrans ?_)
  exact (coefficient_succ _ _ _).eqTrans ((matId_at _ _ _ hi (le_trans (le_succ_self _) hj)).eqSymm.eqTrans
    (col_at _ _ _ _ _ hi ht).eqSymm)

theorem identity_column (D U B r m j : PTm n) (hj : Γ ⊢[PRAAx] lt j m)
    (h : Γ ⊢[PRAAx] same (col D r j) (rightMap U B r r one) r one) :
    Γ ⊢[PRAAx] same (col (rightMap D (matId m) r m m) r j) (col D r j) r one := by
  unfold same row
  ipra_enter [hi,ht] with [hj,h] using [subst_col,subst_matId,subst_rightMap,subst_same]
  have a := canonical_at (canonical_of_same h (rightMap_canonical _ _ _ _ _)) hi ht
  ipra_scope [i,t] sh Δ shifting [D,r,j]
  have l := col_at D' r' j' i t hi ht
  refine (col_at _ _ _ _ _ hi ht).eqTrans ((rightMap_id_right_at _ _ _ _ _ hi hj).eqTrans ?_)
  exact (recode_eq _ (GaussianRationalHorner.canonical_congr l.eqSymm a)).eqTrans l.eqSymm

#print axioms reversed_col
#print axioms reversed_step
#print axioms shifted_unit
#print axioms identity_column

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeKrylov
