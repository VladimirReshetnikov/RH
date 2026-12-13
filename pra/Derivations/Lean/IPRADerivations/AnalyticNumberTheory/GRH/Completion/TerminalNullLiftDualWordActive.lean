import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullLiftDualBasic

/-! An occupied digit permits subtracting its place value without truncation. -/

set_option autoImplicit false
set_option maxHeartbeats 630000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftDual

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open TerminalFillingTraceLabelCounts (degreeCounts subst_degreeCounts)
open TerminalFillingKronecker (substitutedExponent totalDegree)
open MinorSubst (degreeWord subst_degreeWord)
open ReplayLinear (multiplicity subst_multiplicity)
open private degreeBody degree_body_at exponentBody exponent_body_at from
  IPRADerivations.Foundations.KroneckerSubstitution

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem active_of_pos (d N a i : PTm n) (pos : Γ ⊢[PRAAx] le one (digitAt d N a i)) :
    Γ ⊢[PRAAx] active d N a i ≐ one :=
  Common.eqb_compl_one_of_ne (.impI (lt_irrefl zero _
    (le_congr (.eqRefl _) Prf.hyp0 pos.wk)))

theorem active_of_zero (d N a i : PTm n) (z : Γ ⊢[PRAAx] digitAt d N a i ≐ zero) :
    Γ ⊢[PRAAx] active d N a i ≐ zero :=
  Common.eqb_compl_zero_of_eq z

theorem lower_add (d N a i k : PTm n) (w : Γ ⊢[PRAAx] degreeWord d N a (succ k))
    (_room : Γ ⊢[PRAAx] le (succ k) d) (hi : Γ ⊢[PRAAx] lt i N)
    (pos : Γ ⊢[PRAAx] le one (digitAt d N a i)) :
    Γ ⊢[PRAAx] lower d a i + pw (succ d) i ≐ a := by
  have e := exponent_body_at (Γ := Γ) (degreeCounts (succ d) a N) (succ d) i
  have small := le_congr e w.andE₁ (term_le_sum _ hi)
  have le := le_trans (le_congr (one_mul _) (.eqRefl _) (mul_le_mul_right _ pos)) small
  exact (add_comm _ _).eqTrans (eq_add_of_le le).eqSymm

#print axioms active_of_pos
#print axioms active_of_zero
#print axioms lower_add

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftDual
