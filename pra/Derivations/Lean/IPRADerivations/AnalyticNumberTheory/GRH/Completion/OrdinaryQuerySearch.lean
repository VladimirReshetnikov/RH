import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryScale

/-! Find the first i at which i + f(i,z) reaches A. All earlier values of f are smaller than A. No monotonicity in the first argument is needed. -/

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

variable {n : ℕ} {Γ : List (Fm PTm n)}

variable (f : PTm 2)

def expenseBody : PTm 2 := var 0 + f

def crossingBody : PTm 2 :=
  monus (fstT (var 1)) (inst2 (expenseBody f) (var 0) (sndT (var 1)))

def crossing (A z : PTm n) :=
  Search.mu (crossingBody f) (succ A) (pairT A z)

theorem expense_at (i z : PTm n) :
    inst2 (expenseBody f) i z = i + inst2 f i z := by
  simp only [inst2,expenseBody,PTm.subst_add,Syn.subst_var,Matrix.cons_val_zero]

theorem crossing_at (A i z : PTm n) :
    Γ ⊢[PRAAx] inst2 (crossingBody f) i (pairT A z) ≐
      monus A (inst2 (expenseBody f) i z) := by
  have e : inst2 (crossingBody f) i (pairT A z) =
      monus (fstT (pairT A z)) (inst2 (expenseBody f) i (sndT (pairT A z))) := by
    unfold crossingBody
    change Syn.subst ![i,pairT A z] _ = _
    simp only [PTm.subst_monus,subst_fstT,subst_inst2,subst_sndT,Syn.subst_var,
      Matrix.cons_val_zero,Matrix.cons_val_one]
  rw [e]
  ipra_rw [fst_pair A z,snd_pair A z]

theorem reaches (A z : PTm n) :
    Γ ⊢[PRAAx] le A (inst2 (expenseBody f) (crossing f A z) z) ⋏ le (crossing f A z) A := by
  have step : Γ ⊢[PRAAx] le A (inst2 (expenseBody f) A z) := by
    rw [expense_at]
    exact le_add_right _ _
  have e := Search.search_found (N := succ A) ((crossing_at f A A z).eqTrans step) (le_refl _)
  exact .andI ((crossing_at f A (crossing f A z) z).eqSymm.eqTrans e.andE₂.andE₁) e.andE₂.andE₂

theorem before (A z i : PTm n) (h : Γ ⊢[PRAAx] lt i (crossing f A z)) :
    Γ ⊢[PRAAx] lt (i + inst2 f i z) A := by
  have no := Search.search_minimal (f := crossingBody f) (N := succ A) (x := pairT A z) h
  rw [← expense_at]
  refine .orE (lt_or_le _ _) Prf.hyp0 ?_
  exact .botE _ (no.wk.impE ((crossing_at f A i z).eqTrans Prf.hyp0))

#print axioms expense_at
#print axioms crossing_at
#print axioms reaches
#print axioms before

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
