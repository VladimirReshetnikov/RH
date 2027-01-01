import IPRADerivations.Analysis.LinearAlgebra.Gram.SpreadBasisIndependent
import IPRADerivations.Foundations.GeneratedModels.EnterTactic
import IPRADerivations.Foundations.StackedRowBlockIndexing

/-! # Reading a lifted basis in a generated model

The observed table may be assembled by different programs before and
after the primary rank. Compare their entries on named block rows and
use the common pivot history to obtain full column rank. -/

set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 20000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadColumnBasis

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GeneratedModels (Generated theory mem_or_iff of_derivation)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.StackedRowBlockIndexing (block_row_index_lt)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalRankNullityCriterion (rank)
open GaussianRationalRightMapRank (rightMap)
open GaussianRationalRowElimination (shape)
open GaussianRationalRowIndependence (transpose)
open GaussianTranslatedNonconstant (recode recode_congr subst_recode)
open TerminalWeylCoefficientSplit (coefficientAgreement equalRow subst_equalRow)

variable {M : PRAModel} {z : M.V} {A B X Z Q b c v m s Y r : PTm 1}

theorem agreement_of_block_entries (gen : Generated M z) (hb : le one b ∈ theory M z)
    (read : ∀ a l j, lt a c ∈ theory M z → lt l b ∈ theory M z → lt j v ∈ theory M z →
      (recode (cell X (b*a+l) j) ≐ recode (cell Y (b*a+l) j)) ∈ theory M z) :
    coefficientAgreement X Y (b*c) v ∈ theory M z := by
  unfold coefficientAgreement
  ipra_model_enter gen [i,hi] using [subst_equalRow]
  unfold equalRow
  ipra_model_enter gen [j,hj] using [Fm.subst_eq,subst_recode,subst_cell]
  have ha := ipra_fact [hb,hi] => Division.quo_lt_of_lt_mul (Common.pos_of_one_le hb) hi
  have hl := ipra_fact [hb] => (div_mod_at (x := i) (Common.pos_of_one_le hb)).andE₂
  ipra_derive [hb,e := read _ _ j ha hl hj]
  ipra_rw [(div_mod_at (x := i) (Common.pos_of_one_le hb)).andE₁] using [subst_recode,subst_cell]
  exact e

theorem lifted_rank_of_entries (gen : Generated M z) (hb : le one b ∈ theory M z)
    (sy : shape Y (b*c) v ∈ theory M z) (hr : (rank A v m ≐ r) ∈ theory M z)
    (h : (rank (transpose B v s) s v ≐ v) ∈ theory M z)
    (hx : coefficientAgreement A (rightMap Q X v (b*c) m) v m ∈ theory M z)
    (hz : coefficientAgreement B (rightMap Q Z v (b*c) s) v s ∈ theory M z)
    (first : ∀ a l j, lt a c ∈ theory M z → lt l b ∈ theory M z → lt j v ∈ theory M z →
      lt j r ∈ theory M z →
      (recode (cell Y (b*a+l) j) ≐ recode (cell X (b*a+l) (position A B v m s j))) ∈ theory M z)
    (last : ∀ a l j, lt a c ∈ theory M z → lt l b ∈ theory M z → lt j v ∈ theory M z →
      le r j ∈ theory M z →
      (recode (cell Y (b*a+l) j) ≐ recode (cell Z (b*a+l) (secondary A B v m s j))) ∈ theory M z) :
    (rank Y (b*c) v ≐ v) ∈ theory M z := by
  have hy : coefficientAgreement Y (lifted A B X Z (b*c) v m s) (b*c) v ∈ theory M z := by
    refine agreement_of_block_entries gen hb ?_
    intro a l j ha hl hj
    have hi := ipra_fact [ha,hl] => block_row_index_lt b c a l ha hl
    rcases mem_or_iff.mp (of_derivation (M := M) (x := z) .nil (lt_or_le j r)) with early | late
    · ipra_derive [hr,h,hi,early,e := first a l j ha hl hj early]
      have pos := lt_congr (.eqRefl j) hr.eqSymm early
      exact e.eqTrans (recode_congr (lifted_primary A B X Z (b*c) v m s _ j h hi pos)).eqSymm
    · ipra_derive [hr,h,hi,hj,late,e := last a l j ha hl hj late]
      have pos := le_congr hr.eqSymm (.eqRefl j) late
      exact e.eqTrans (recode_congr (lifted_secondary A B X Z (b*c) v m s _ j h hi pos hj)).eqSymm
  ipra_derive [sy,h,hx,hz,hy]
  exact lifted_rank_of_readings A B X Z Q (b*c) v m s Y sy h hx hz hy

#print axioms agreement_of_block_entries
#print axioms lifted_rank_of_entries

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadColumnBasis
