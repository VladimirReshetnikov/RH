import IPRADerivations.Foundations.MaximalContexts.Model
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalModelScalar
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryCalibratedSamples

/-! The truth set at a given element of a countable arithmetic model is maximal. The ordinary cofinal guard belongs to the fragment preserved by negative translation. -/

set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalModelGuard

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.NegativeTranslation (Retained)
open OrdinaryInvolutionQueryRule (Request)
export LeanProofs.IPRA.Foundations.GeneratedModels
  (theory maximal)

/-- The cofinal guard is built from quantifier-free formulas using only conjunction
and universal quantification. Apply the same decomposition to negative translation
and to restriction to a term hull. -/
theorem universal (r : Request) (t : PTm 1) (P : {k : ℕ} → Fm PTm k → Prop)
    (qf : ∀ {k : ℕ} {a : Fm PTm k}, a.QF → P a)
    (both : ∀ {k : ℕ} {a b : Fm PTm k}, P a → P b → P (a ⋏ b))
    (every : ∀ {k : ℕ} {a : Fm PTm (k+1)}, P a → P (Fm.all a)) :
    P (r.cofinalGuard t) := by
  refine both (both (qf (le_QF _ _)) (both
    (both (qf (le_QF _ _)) (every (qf ?_))) (qf ⟨trivial, trivial⟩))) (qf (le_QF _ _))
  exact ⟨le_QF _ _, lt_QF _ _, trivial, trivial⟩

theorem retained (r : Request) (t : PTm 1) : Retained (r.cofinalGuard t) :=
  universal r t @Retained @Retained.qf @Retained.and @Retained.all

#print axioms retained

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalModelGuard
