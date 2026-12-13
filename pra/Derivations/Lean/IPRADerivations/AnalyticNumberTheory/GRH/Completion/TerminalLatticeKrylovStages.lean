import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeKrylovReverse

/-! Read the actual multiplication algorithm as an orbit under the
descending monic companion. No hypothesis about the later columns
is required. -/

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

variable {n : ℕ} {Γ : List (Fm PTm n)}

def modulus (F m : PTm n) := monicValues (matrix F m one) m (embed scalarZero)
def transition (F m : PTm n) := scalarCompanion (modulus F m) m
def stageColumn (F H m j : PTm n) :=
  column (values (stage (matrix F m one) (matrix H m one) m zero zero j) m (embed scalarZero)) m

ipra_subst modulus
ipra_subst transition
ipra_subst stageColumn [column]

theorem read_stage (F H m j : PTm n) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] same (col (down (action F H m) m) m j) (stageColumn F H m j) m one := by
  unfold same row
  ipra_enter [hi,ht] with [hj] using [subst_col,subst_down,subst_action,subst_stageColumn]
  ipra_scope [i,t] sh Δ shifting [F,H,m,j]
  ipra_rw [only_zero _ ht] using [subst_cell]
  have e := multiplication_matrix_cell (matrix F' m' one) (matrix H' m' one) m' zero zero
    (embed scalarZero) (slot m' i) j' (slot_range _ _ hi) hj
  exact (col_at _ _ _ _ _ hi (le_refl one)).eqTrans ((down_at _ _ _ _ hi hj).eqTrans
    (e.eqTrans ((Foundations.SequenceComposition.entry_congr (.eqRefl _) (slot_complement _ _ hi)).eqTrans
      (column_lookup _ _ _ hi).eqSymm)))

theorem next_stage (F H m j : PTm n) (hm : Γ ⊢[PRAAx] le one m) :
    Γ ⊢[PRAAx] same (stageColumn F H m (succ j))
      (rightMap (transition F m) (stageColumn F H m j) m m one) m one := by
  unfold same row
  ipra_enter [hi,ht] with [hm] using [subst_stageColumn,subst_transition,subst_rightMap]
  ipra_scope [i,t] sh Δ shifting [F,H,m,j]
  ipra_rw [only_zero _ ht] using [subst_cell]
  have e := multiplication_stage_succ (matrix F' m' one) (matrix H' m' one) m' zero zero j'
    (embed scalarZero) i hm (embedded_row_shape F' m' zero) (embedded_row_shape H' m' zero) hi
  exact (column_lookup _ _ _ hi).eqTrans (e.eqTrans (right_map_cell _ _ _ _ _ _ _ hi (le_refl one)).eqSymm)

theorem stages (F H m : PTm n) :
    Γ ⊢[PRAAx] follows (down (action F H m) m) (transition F m) m := by
  unfold follows
  ipra_enter [hj] using [subst_col,subst_down,subst_action,subst_transition,subst_same,subst_rightMap]
  ipra_scope j sh Δ shifting [F,H,m]
  have h := le_trans (le_succ_self _) hj
  exact chain (read_stage F' H' _ _ hj) (chain (next_stage F' H' _ j (le_trans (Common.one_le_succ _) h))
    (pre _ _ (flip (read_stage F' H' _ _ h))))

#print axioms read_stage
#print axioms next_stage
#print axioms stages

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeKrylov
