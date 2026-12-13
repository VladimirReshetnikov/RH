import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryDominantCutoff

/-! Compare arithmetic scales with the primitive recursive closure of the query. If a term in the query and B already reaches A, then every query bound exceeded by A is also eventually exceeded by B. -/

set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open TerminalModelGuard (theory maximal)
open TerminalContext (Uses close)
open TerminalRateAccount (prepend item)
open NearRowsCofinal (cutoffCoordinate)
open SignedGammaWindowSelection.Grid (scalarAt)

variable {Γ : List (Fm PTm 1)}

variable {M : PRAModel} {x : M.V} {A B : PTm 1}

/-- The scale A exceeds every unary term in the second coordinate of the input. -/
def AboveQuery (M : PRAModel) (x : M.V) (A : PTm 1) : Prop :=
  ∀ k : PTm 1, lt (queryBound k) A ∈ theory M x

theorem dominates.cutoff (h : dominates M x) : AboveQuery M x cutoffCoordinate :=
  h.strict

theorem AboveQuery.mono (ha : AboveQuery M x A) (h : le A B ∈ theory M x) : AboveQuery M x B := by
  intro k
  have use := prepend (ha k) (prepend h (by simp [Uses] : Uses (theory M x) []))
  exact close (maximal M x) use (le_trans Prf.hyp0 Prf.hyp1)

theorem AboveQuery.positive (ha : AboveQuery M x A) : le one A ∈ theory M x := by
  have h := ha zero
  simp only [queryBound,scalarAt,PTm.subst_zero] at h
  exact h

theorem AboveQuery.high (ha : AboveQuery M x A) : M.Nonstandard (M.tm.eval A ![x]) := by
  intro k
  have h := ha (num k)
  simp only [queryBound,scalarAt,PTm.subst_num] at h
  exact (TerminalHenkin.above M x A k).mp h

def query : PTm 1 := sndT (var 0)

def majorant (f : PTm 2) (k : PTm 1) := ap2 (sumF f) (succ k) (var 0)

theorem inverse_bound (f : PTm 2) (k : PTm 1)
    (ha : Γ ⊢[PRAAx] lt (queryBound (majorant f k)) A)
    (h : Γ ⊢[PRAAx] le A (inst2 f B query)) :
    Γ ⊢[PRAAx] lt (queryBound k) B := by
  refine .orE (lt_or_le (queryBound k) B) Prf.hyp0 ?_
  have u := term_le_sum f (x := query) (Common.succ_le_succ
    (Prf.hyp0 : le B (queryBound k) :: Γ ⊢[PRAAx] le B (queryBound k)))
  simp only [queryBound,scalarAt,majorant,subst_ap2,PTm.subst_succ,Syn.subst_var] at ha
  exact le_lt_absurd _ (le_trans h.wk u) ha.wk

theorem AboveQuery.inverse (ha : AboveQuery M x A) (f : PTm 2)
    (h : le A (inst2 f B query) ∈ theory M x) : AboveQuery M x B := by
  intro k
  have use := prepend (ha (majorant f k)) (prepend h (by simp [Uses] : Uses (theory M x) []))
  exact close (maximal M x) use (inverse_bound f k Prf.hyp0 Prf.hyp1)

#print axioms dominates.cutoff
#print axioms AboveQuery.mono
#print axioms AboveQuery.positive
#print axioms AboveQuery.high
#print axioms inverse_bound
#print axioms AboveQuery.inverse

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
