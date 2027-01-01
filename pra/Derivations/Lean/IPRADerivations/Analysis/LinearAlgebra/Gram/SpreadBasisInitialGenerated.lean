import IPRADerivations.Analysis.LinearAlgebra.Gram.SpreadBasisGenerated
import IPRADerivations.Analysis.LinearAlgebra.Gram.SpreadBasisInitial

/-! # Reading an initial segment of the independent columns

It suffices to read as many pivots as the required rank. The number
of ambient rows may be larger and the second family may span only a
proper subspace. -/

set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 20000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadColumnBasis

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GeneratedModels (Generated theory mem_or_iff of_derivation)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.StackedRowBlockIndexing (block_row_index_lt)
open GaussianPolynomialDeterminantTerms (cell)
open GaussianRationalRankNullityCriterion (rank)
open GaussianRationalRowElimination (shape)
open GaussianTranslatedNonconstant (recode recode_congr)
open TerminalWeylCoefficientSplit (coefficientAgreement)

variable {M : PRAModel} {z : M.V} {A B b c m s Y k r : PTm 1}

theorem initial_rank_of_entries (gen : Generated M z) (hb : le one b ∈ theory M z)
    (sy : shape Y (b*c) k ∈ theory M z) (hr : (rank A (b*c) m ≐ r) ∈ theory M z)
    (fit : le k (rank (combined A B (b*c) m s) (b*c) (m+s)) ∈ theory M z)
    (first : ∀ a l j, lt a c ∈ theory M z → lt l b ∈ theory M z → lt j k ∈ theory M z →
      lt j r ∈ theory M z →
      (recode (cell Y (b*a+l) j) ≐ recode (cell A (b*a+l) (position A B (b*c) m s j))) ∈ theory M z)
    (last : ∀ a l j, lt a c ∈ theory M z → lt l b ∈ theory M z → lt j k ∈ theory M z →
      le r j ∈ theory M z →
      (recode (cell Y (b*a+l) j) ≐ recode (cell B (b*a+l) (secondary A B (b*c) m s j))) ∈ theory M z) :
    (rank Y (b*c) k ≐ k) ∈ theory M z := by
  have hy : coefficientAgreement Y (frame A B (b*c) m s) (b*c) k ∈ theory M z := by
    refine agreement_of_block_entries gen hb ?_
    intro a l j ha hl hj
    have hi := ipra_fact [ha,hl] => block_row_index_lt b c a l ha hl
    have pick := ipra_fact [hj,fit] => lt_of_lt_of_le hj fit
    rcases mem_or_iff.mp (of_derivation (M := M) (x := z) .nil (lt_or_le j r)) with early | late
    · ipra_derive [hr,hi,pick,early,e := first a l j ha hl hj early]
      have pos := lt_congr (.eqRefl j) hr.eqSymm early
      exact e.eqTrans (recode_congr (initial_primary_at A B (b*c) m s _ j hi pos pick)).eqSymm
    · ipra_derive [hr,hi,pick,late,e := last a l j ha hl hj late]
      have pos := le_congr hr.eqSymm (.eqRefl j) late
      exact e.eqTrans (recode_congr (initial_secondary_at A B (b*c) m s _ j hi pos pick)).eqSymm
  ipra_derive [sy,fit,hy]
  exact initial_frame_rank A B (b*c) m s Y k sy fit hy

#print axioms initial_rank_of_entries

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadColumnBasis
