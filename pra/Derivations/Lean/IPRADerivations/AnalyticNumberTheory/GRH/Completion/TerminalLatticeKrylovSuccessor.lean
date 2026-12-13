import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeKrylovShift

/-! All positive-index columns intertwine exactly. At index zero
the remaining relation is just the monic polynomial on the input vector. -/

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

theorem positive (U b F r m j : PTm n) (hj : Γ ⊢[PRAAx] lt (succ j) m) :
    Γ ⊢[PRAAx] same
      (col (rightMap (reversed U b r m) (transition F m) r m m) r (succ j))
      (col (rightMap U (reversed U b r m) r r m) r (succ j)) r one := by
  let D := reversed U b r m
  have h := le_trans (le_succ_self _) hj
  have a := reversed_step U b r m j hj
  refine chain (col_product D _ _ _ _ _ hj) (chain (pre D r (shifted_unit F _ _ hj)) ?_)
  refine chain (flip (col_product D (matId m) _ _ _ _ h)) (chain (identity_column _ _ _ _ _ _ h a) ?_)
  exact chain a (flip (col_product U D _ _ _ _ hj))

theorem top_power (U b r m : PTm n) (hm : Γ ⊢[PRAAx] le one m) :
    Γ ⊢[PRAAx] same (col (rightMap U (reversed U b r m) r r m) r zero) (orbit U b r m) r one := by
  refine chain (col_product _ _ _ _ _ _ hm) (chain (pre _ _ (reversed_col _ _ _ _ _ hm)) ?_)
  have e : Γ ⊢[PRAAx] m ≐ succ (slot m zero) :=
    (monus_zero _).eqSymm.eqTrans (Common.monus_succ_of_lt hm)
  have l : Γ ⊢[PRAAx] orbit U b r m ≐ rightMap U (orbit U b r (slot m zero)) r r one := by
    have z : Γ ⊢[PRAAx] orbit U b r m ≐ orbit U b r (succ (slot m zero)) := by
      ipra_congr (orbit (var 1) (var 2) (var 3) (var 0) : PTm 4)
        with [e,.eqRefl U,.eqRefl b,.eqRefl r]
    exact z.eqTrans (orbit_succ _ _ _ _)
  ipra_rw [l] using [subst_same]
  exact same_refl _ _ _

theorem exact_near {p k A B r m : PTm n} (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] same A B r m) : Γ ⊢[PRAAx] near p k A B r m := by
  unfold near matDivisible matDivisibleRow
  ipra_enter [hi,hj] with [h,hp] using [subst_same,subst_matSub,Fermat.subst_prime]
  exact qDivisible_congr _ _ ((matSub_at _ _ _ _ _ _ hi hj).eqTrans
    ((qsub_congr (read h hi hj) (.eqRefl _)).eqTrans (GaussianCoefficientNormOrder.qsub_self _))).eqSymm
      (qDivisible_qzero _ _ hp)

#print axioms positive
#print axioms top_power
#print axioms exact_near

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeKrylov
