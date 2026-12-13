import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullReplayGradeTransfer

/-! A charge paid in the coefficient can be removed from the grade.
Any positive charge supplies the full factor of p required at a low grade. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.ReplayLinear

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open Primes (prime)

variable {n : ℕ} {Γ : List (Fm PTm n)}

open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (dvd_of_eq')

theorem paid_grade (p V D I g z a y c : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hI : Γ ⊢[PRAAx] le I D)
    (hg : Γ ⊢[PRAAx] le g (a + V*D*c)) (eq : Γ ⊢[PRAAx] rem y p ≐ rem (pw p c * z) p)
    (h : Γ ⊢[PRAAx] gradedEquations p V D I g z) :
    Γ ⊢[PRAAx] gradedEquations p V D I a y := by
  ipra_cases (eq_or_ne c zero) as [hz,pos] with [hp,hI,hg,eq,h]
  · ipra_rw [hz,mul_zero,add_zero] at hg
    exact transfer_grade p V D I g z a y (pw p c) hp hI hg eq h
  refine .andI (graded_shift V D I a hI) (graded_scalar p V I a y hp (.orI₁ ?_))
  refine eq.eqTrans (dvd_of_eq' (Common.pos_of_two_le hp.andE₁)
    (w := pw p (pred c) * z) ?_)
  have e := Common.pos_of_one_le (OrderTactics.one_le_of_ne_zero pos)
  have u := (congrAp2 powF e (.eqRefl p)).eqTrans (pw_succ _ _)
  exact (congrMul u (.eqRefl z)).eqTrans (by ipra_ring)

#print axioms paid_grade

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.ReplayLinear
