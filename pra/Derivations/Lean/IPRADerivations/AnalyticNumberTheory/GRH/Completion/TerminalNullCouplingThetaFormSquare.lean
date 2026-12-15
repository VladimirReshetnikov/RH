import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaPairResolution
import IPRADerivations.Algebra.FiniteSeries.WordSquare

/-! The quadratic term of a network form fits below the cubic block.

The same bound holds after multiplying the argument by a fixed
coefficient. The scale changes the coefficients in each degree. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Algebra
open Primes (prime)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem form_square_bound (p F R S d L M h : PTm n)
    (hp : Γ ⊢[PRAAx] le one p) :
    let N := wordLength d L
    let B := FiniteSeries.wordBlock d L
    Γ ⊢[PRAAx] jetBound p F N (jetPower p F R S N (networkForm p F R S d L M h) two)
      (B+B+B) := by
  refine network_square_bound _ _ _ _ _ _ _ _ (unit (monicPacket p F zero zero)) hp ?_
  ipra_enter [hu] using [subst_variableTable,subst_unit,subst_monicPacket,subst_wordLength,
    subst_wordIndex,pw]
  exact variable_at _ _ _ _ _ hu

theorem scaled_form_square (p F R S d L M h X : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw p F)) :
    let N := wordLength d L
    let B := FiniteSeries.wordBlock d L
    let A := networkForm p F R S d L M h
    Γ ⊢[PRAAx] jetBound p F N (jetPower p F R S N (jetAct p F R S N X A) two) (B+B+B) := by
  intro N B A
  ipra_rw [jet_act_power p F R S N X A two hp hF hR] using [subst_jetBound]
  exact jet_bound_act _ _ _ _ _ _ _ _ (form_square_bound _ _ _ _ _ _ _ _ (le_trans Common.one_le_two hp))

#print axioms form_square_bound
#print axioms scaled_form_square

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
