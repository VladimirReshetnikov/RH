import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingSourcePlan

/-! Read the coefficient table under the two binders for a source term and a lifted assignment. -/

set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst

open_ipra
open LeanProofs.IPRA.Analysis
open MinorSubst (volume)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem read_frequencies_under_binders {Δ : List (Fm PTm 3)}
    (p F S H d U J : PTm 1) (P : PTm 2)
    (wide : Δ ⊢[PRAAx] le (pw (succ (Syn.shift (Syn.shift d))) (Syn.shift (Syn.shift U)))
      (Syn.shift (Syn.shift J)))
    (pure : Δ ⊢[PRAAx] homogeneous (Syn.shift (Syn.shift d)) (Syn.shift (Syn.shift U))
      (Syn.shift P) (Syn.shift (Syn.shift d))) :
    Δ ⊢[PRAAx] readSource p F S H d U (frequencies P) (Syn.shift (Syn.shift J))
        (Syn.shift (Syn.shift (var 0))) (Syn.shift (var 0)) (var 0) ≐
      wordValue (Syn.shift (Syn.shift p)) (Syn.shift (Syn.shift F)) (Syn.shift (Syn.shift S))
        (Syn.shift (Syn.shift H)) (var 0) (Syn.shift (Syn.shift d)) (Syn.shift (Syn.shift U))
        (Syn.shift P) := by
  have index : inst2 P (Syn.shift (var 0)) (Syn.shift (Syn.shift (var 0)) : PTm 3) = Syn.shift P := by
    have h := congrArg (fun t : PTm 2 => Syn.shift t) (source_index P)
    simpa only [Syn.shift,subst_inst2] using h
  have ev (u : PTm 1) : inst1 u (Syn.shift (Syn.shift (var 0)) : PTm 3) = Syn.shift (Syn.shift u) := by
    have h := congrArg (fun t : PTm 2 => Syn.shift t) (MinorLift.substitute_slot u)
    simpa only [Syn.shift,subst_inst1,Syn.subst_var,Fin.succ_zero_eq_one] using h
  have read := read_frequencies (Γ := Δ) p F S H d U P (Syn.shift (Syn.shift J))
    (Syn.shift (Syn.shift (var 0))) (Syn.shift (var 0)) (var 0)
  simp only [index,ev] at read
  exact read wide pure

#print axioms read_frequencies_under_binders

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst
