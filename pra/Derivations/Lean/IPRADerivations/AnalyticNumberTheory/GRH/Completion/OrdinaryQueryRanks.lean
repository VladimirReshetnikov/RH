import IPRADerivations.Foundations.GeneratedModels.Derivations
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryIntermediate

/-! The near rank, auxiliary rank and field exponent all exceed every term in the query. In particular root growth can be absorbed before the selected field size is reached. -/

set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra
open LeanProofs.IPRA.Foundations.GeneratedModels (of_derivation)
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open TerminalRateAccount (item)
open NearRowsCofinal (cutoffCoordinate)
open SignedGammaWindowSelection.Grid (scalarAt)
open PrimeRemainderAdmissibleRanks (nearRank auxiliaryRank fieldExponent admissible_rank_bounds)

variable {Γ : List (Fm PTm 1)}

variable {M : PRAModel} {x : M.V} {A B : PTm 1}

theorem AboveQuery.square (h : AboveQuery M x (A*A)) : AboveQuery M x A := by
  refine h.inverse (var 0 * var 0) ?_
  simp only [inst2,PTm.subst_mul,Syn.subst_var,Matrix.cons_val_zero]
  exact of_derivation .nil (le_refl _)

theorem AboveQuery.exponent (h : AboveQuery M x (pw two A)) : AboveQuery M x A := by
  refine h.inverse (pw two (var 0)) ?_
  simp only [inst2,pw,subst_ap2,Syn.subst_var,Matrix.cons_val_zero,two,one,PTm.subst_succ,PTm.subst_zero]
  exact of_derivation .nil (le_refl _)

theorem AboveQuery.ranks (h : AboveQuery M x A) :
    AboveQuery M x (nearRank A) ∧ AboveQuery M x (auxiliaryRank A) ∧
    AboveQuery M x (fieldExponent A) := by
  have use := ipra_uses [h.positive]
  have facts := admissible_rank_bounds A (item use 0)
  have m := (h.mono (B := nearRank A*nearRank A) (of_derivation use facts.andE₁)).square
  have aux := le_trans (le_base_pw (Common.one_le_succ (num 4))) facts.andE₂.andE₂.andE₁
  have pow : AboveQuery M x (pw two (fieldExponent A)) := by
    have lo := le_base_pw (Γ := [le one A]) (a := nearRank A) (Common.one_le_succ (num 21))
    exact m.mono (of_derivation use (le_congr (.eqRefl _) facts.andE₂.andE₂.andE₂.andE₂.eqSymm lo))
  exact ⟨m,h.mono (of_derivation use aux),pow.exponent⟩

#print axioms AboveQuery.square
#print axioms AboveQuery.exponent
#print axioms AboveQuery.ranks

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
