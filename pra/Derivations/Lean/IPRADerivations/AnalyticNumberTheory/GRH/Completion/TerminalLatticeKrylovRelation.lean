import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeKrylovSuccessor

/-! It suffices to impose the monic relation on b. The other
columns of the same matrix identity follow exactly by shifting. -/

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

def relation (p k F U b r m : PTm n) :=
  near p k (rightMap (reversed U b r m) (col (transition F m) m zero) r m one)
    (orbit U b r m) r one

ipra_subst relation

def followsTail (A B r m : PTm n) :=
  Fm.all (lt (succ (var 0)) (Syn.shift m) ⟶
    same (col (Syn.shift A) (Syn.shift r) (succ (var 0)))
      (col (Syn.shift B) (Syn.shift r) (succ (var 0))) (Syn.shift r) one)

ipra_subst followsTail [Syn.subst_shift, Syn.shift_subst]

theorem assemble {p k A B r m : PTm n} (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] near p k (col A r zero) (col B r zero) r one)
    (s : Γ ⊢[PRAAx] followsTail A B r m) : Γ ⊢[PRAAx] near p k A B r m := by
  unfold near matDivisible matDivisibleRow
  ipra_enter [hi,hj] with [h,s,hp] using [subst_near,subst_col,subst_matSub,
    subst_followsTail,Fermat.subst_prime]
  ipra_scope [i,j] sh Δ shifting [p,k,A,B,r]
  have e : Δ ⊢[PRAAx] near p' k' (col A' r' j) (col B' r' j) r' one := by
    ipra_rcases zero_or_succ j as z | z with [h,s,hp,hj]
    · ipra_rw [z] using [subst_near,subst_col]
      exact h
    · ipra_rw [z] using [subst_near,subst_col]
      apply exact_near hp
      have l := lt_congr z (.eqRefl _) hj
      ipra_specialize s at (pred j) as a with [l] using [followsTail,subst_same,subst_col]
      exact a
  exact qDivisible_congr _ _ ((matSub_at _ _ _ _ _ _ hi hj).eqTrans
    (qsub_congr (col_at _ _ _ _ _ hi (le_refl one)).eqSymm
      (col_at _ _ _ _ _ hi (le_refl one)).eqSymm)).eqSymm (near_at e hi (le_refl one))

theorem intertwine (p k F U b r m : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hm : Γ ⊢[PRAAx] le one m) (h : Γ ⊢[PRAAx] relation p k F U b r m) :
    Γ ⊢[PRAAx] near p k (rightMap (reversed U b r m) (transition F m) r m m)
      (rightMap U (reversed U b r m) r r m) r m := by
  refine assemble hp (transport (col_product _ _ _ _ _ _ hm) (top_power _ _ _ _ hm) h) ?_
  unfold followsTail
  ipra_enter [hj] using [subst_same,subst_col,subst_reversed,subst_transition,subst_rightMap]
  exact positive _ _ _ _ _ _ hj

#print axioms assemble
#print axioms intertwine

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeKrylov
