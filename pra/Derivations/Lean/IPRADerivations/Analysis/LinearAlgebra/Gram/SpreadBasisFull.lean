import IPRADerivations.Analysis.LinearAlgebra.Gram.SpreadBasisWitness
import IPRADerivations.Foundations.FilteredFullPrefix

/-! # An independent first block is retained in its original order -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadColumnBasis

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.FilteredEnumeration (rank_prefix_of_full sel_spec)
open GaussianRationalPivotColumnRestriction (retained_count)
open GaussianRationalPivotHistoryCount (markedBody)
open GaussianRationalRankNullityCriterion (rank finalHistory)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem position_of_full_rank (A B v m s j : PTm n)
    (full : Γ ⊢[PRAAx] rank A v m ≐ m) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] position A B v m s j ≐ j := by
  let H := finalHistory (combined A B v m s) v (m+s)
  have cut := SpreadPivotHistory.initial_rank (Γ := Γ) A _ v m s (first_block A B v m s)
  have count := (retained_count H m).eqTrans (cut.eqTrans full)
  have early := lt_congr (.eqRefl _) full.eqSymm hj
  have fit := lt_of_lt_of_le early (primary_rank_le_combined A B v m s)
  have hi := initial_primary_column A B v m s j early fit
  have pick := sel_spec markedBody (lt_congr (.eqRefl _) (retained_count H (m+s)).eqSymm fit)
  exact (rank_prefix_of_full count (le_of_lt hi)).eqSymm.eqTrans pick.andE₂.andE₂

#print axioms position_of_full_rank

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadColumnBasis
