import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaZeroReciprocal

/-! The full translation subgroup law, the common isolation radius, and a computed bound for the reciprocal throughout every punctured zero neighborhood. -/

set_option autoImplicit false
set_option maxHeartbeats 145000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaZeroGroupLaw

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianNameReciprocal (apart)
open TerminalVacuumJacobiSigmaNormalize (sigmaF sigma)
open TerminalVacuumJacobiSigmaLatticeZero (vanishes)
open TerminalVacuumJacobiSigmaLatticeDistance (distance atPoint)
open TerminalVacuumJacobiSigmaLatticeIsolation (anchor near)
open TerminalVacuumJacobiSigmaZeroGroup (translate translated_isolation)
open TerminalVacuumJacobiSigmaZeroReciprocal (height translated)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def statement (B d H : PTm n) (a b r s u v : ZT n) :=
  let A := vanishes B d H a b
  let N := near B d H (a-r) (b-s) u v
  let K := anchor B d H (a-r) (b-s) u v
  (le one B ⋏ le (num 5) d ⋏ vanishes B d H r s) ⟶
    (Fm.iff A (vanishes B d H (a+r) (b+s)) ⋏ Fm.iff A (vanishes B d H (a-r) (b-s))) ⋏
      ((le one H ⋏ N) ⟶ Fm.iff A (atPoint B (a-r) (b-s) u v) ⋏
        (le one (distance B (a-r) (b-s) u v) ⟶
          apart sigmaF (height B d H K a b r s) (sigma B d H a b)))

theorem result (B d H : PTm n) (a b r s u v : ZT n) :
    Γ ⊢[PRAAx] statement B d H a b r s u v := by
  refine .impI ?_
  have h : (le one B ⋏ le (num 5) d ⋏ vanishes B d H r s) :: Γ ⊢[PRAAx]
      le one B ⋏ le (num 5) d ⋏ vanishes B d H r s := Prf.hyp0
  ipra_obtain ⟨hB,hd,hz⟩ := h
  refine .andI (translate B d H a b r s hB hd hz) (.impI ?_)
  refine .andI (translated_isolation B d H a b r s u v hB.wk hd.wk Prf.hyp0.andE₁ hz.wk Prf.hyp0.andE₂) ?_
  exact .impI (translated B d H a b r s u v hB.wk.wk hd.wk.wk Prf.hyp0.andE₁.wk hz.wk.wk
    Prf.hyp0.andE₂.wk Prf.hyp0)

theorem translated_isolation_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 15
    (statement (var 0) (var 1) (var 2)
      ⟨var 3,var 4⟩ ⟨var 5,var 6⟩ ⟨var 7,var 8⟩ ⟨var 9,var 10⟩ ⟨var 11,var 12⟩ ⟨var 13,var 14⟩) :=
  closeUniv 15 (result _ _ _ _ _ _ _ _ _)

#print axioms result
#print axioms translated_isolation_closed

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaZeroGroupLaw
