import IPRADerivations.Analysis.LinearAlgebra.Gram.SpreadBasisInitial
import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianRankWitness
import IPRADerivations.Core.OffsetOrder
import IPRADerivations.Foundations.StackedRowBlockIndexing

/-! # A nonzero entry of the first primary pivot

Appending columns preserves the count of pivots in the first block.
The first column of the pivot frame therefore comes from that block
whenever its rank is positive. Read a nonzero entry in this column
by applying the rank witness to the one-column prefix. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadColumnBasis

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.FilteredEnumeration (rank_mono)
open LeanProofs.IPRA.Foundations.GeneratedModels (Generated theory of_derivation)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.StackedRowBlockIndexing (block_row_index_lt)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalHorner (qzero subst_qzero)
open GaussianRationalPivotColumnRestriction (retained_count)
open GaussianRationalPivotHistoryCount (markedBody)
open GaussianRationalRankNullityCriterion (rank finalHistory)
open GaussianRationalRowElimination (shape)
open GaussianRationalRowIndependence (transpose transpose_lookup transpose_shape subst_transpose)
open GaussianTranslatedNonconstant (recode recode_congr subst_recode)
open TerminalWeylCoefficientSplit (coefficientAgreement equalRow agreement_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem primary_rank_le_combined (X B R m s : PTm n) :
    Γ ⊢[PRAAx] le (rank X R m) (rank (combined X B R m s) R (m+s)) := by
  let H := finalHistory (combined X B R m s) R (m+s)
  have cut := SpreadPivotHistory.initial_rank (Γ := Γ) X _ R m s (first_block X B R m s)
  exact le_congr ((retained_count H m).eqTrans cut) (retained_count H (m+s))
    (rank_mono markedBody (le_add_right m s) H)

theorem transpose_prefix_agrees (A R N k : PTm n) (fit : Γ ⊢[PRAAx] le k N) :
    Γ ⊢[PRAAx] coefficientAgreement (transpose (transpose A R N) k R) A R k := by
  unfold coefficientAgreement equalRow
  ipra_enter [hi,hj] with [fit] using [subst_transpose,subst_recode,subst_cell]
  ipra_scope [i,j] _ _ shifting [A,R,N,k]
  exact recode_congr ((transpose_lookup (transpose A' R' N') k' R' i j hi hj).eqTrans
    (transpose_lookup A' R' N' j i (lt_of_lt_of_le hj fit) hi))

theorem nonzero_first_primary {M : PRAModel} {z : M.V} {X b c m r : PTm 1}
    (B s : PTm 1) (gen : Generated M z) (hr : (rank X (b*c) m ≐ r) ∈ theory M z)
    (pos : le one r ∈ theory M z) :
    ∃ h l, lt h c ∈ theory M z ∧ lt l b ∈ theory M z ∧
      neg (recode (cell X (b*h+l) (position X B (b*c) m s zero)) ≐ qzero) ∈ theory M z := by
  let R := b*c
  let N := rank (combined X B R m s) R (m+s)
  let A := frame X B R m s
  let T := transpose (transpose A R N) one R
  have first := ipra_fact [hr,pos] => le_congr (.eqRefl _) hr.eqSymm pos
  have fit := ipra_fact [first] => le_trans first (primary_rank_le_combined X B R m s)
  have agree := ipra_fact [fit] => transpose_prefix_agrees A R N one fit
  have st : shape T R one ∈ theory M z := of_derivation .nil (transpose_shape _ _ _)
  have ht : le one (rank T R one) ∈ theory M z := by
    ipra_derive [fit,agree,st]
    exact le_congr (.eqRefl _) (initial_frame_rank X B R m s T one st fit agree).eqSymm (le_refl _)
  obtain ⟨h,l,j,hh,hl,hj,nz⟩ := GaussianRankWitness.nonzero_block_cell gen st ht
  have hi := ipra_fact [hh,hl] => block_row_index_lt b c h l hh hl
  refine ⟨h,l,hh,hl,?_⟩
  ipra_derive [hi,hj,nz,first,fit,agree]
  ipra_rw [Order.eq_zero_of_lt_one hj] at nz using [neg,subst_recode,subst_cell,subst_qzero]
  have read := (agreement_at T A R one (b*h+l) zero agree hi (le_refl one)).eqTrans
    (recode_congr (initial_primary_at X B R m s (b*h+l) zero hi first fit))
  exact .impI (nz.wk.impE (read.wk.eqTrans .hyp0))

#print axioms primary_rank_le_combined
#print axioms transpose_prefix_agrees
#print axioms nonzero_first_primary

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadColumnBasis
