import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullGradeBudgetLive
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullJetPrice

/-! Charging the replay entries already pays the filling. The remaining slot grade uses only the network cost. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.ReplayLinear

open_ipra
open LeanProofs.IPRA.Analysis
open Primes (prime)
open GaussianRationalHorner (qzero)
open TerminalJetDivisibility (coefficient)
open MinorSource (records sites targets width degree)
open MinorAxis (setup)
open GradeBudget (histogram enough amount filling)

variable {n : ℕ} {Γ : List (Fm PTm n)}

variable (a : FamilyNetwork n)

theorem residual_amount (E V G C m b W I e : PTm n)
    (hb : Γ ⊢[PRAAx] le b a.N)
    (shape : Γ ⊢[PRAAx] setup (records a.records E V G C m a.Q b) a.records a.Q)
    (num : Γ ⊢[PRAAx] enough (histogram a V) a.counts a.Q a.N)
    (live : let T := records a.records E V G C m a.Q b
            let r := width a.records a.Q
            Γ ⊢[PRAAx] neg (coefficient (slotFilling b (sites T a.records a.Q)
              (targets T a.records a.Q) r) r (degree T a.records a.Q) e ≐ qzero)) :
    let T := records a.records E V G C m a.Q b
    let d := degree T a.records a.Q
    Γ ⊢[PRAAx] le (amount a b W zero I d e) (I * a.cost) := by
  have exactGrade := GradeBudget.live_exact a E V G C m b W zero I e hb shape live
  have h := exactGrade.eqTrans ((congrAdd (.eqRefl _)
    ((congrMul (mul_zero _) (.eqRefl _)).eqTrans (zero_mul _))).eqTrans (add_zero _))
  exact le_congr h.eqSymm (.eqRefl _) (mul_le_mul_left _ (GradeBudget.observed_le a V num))

theorem residual_allowance (E V G C m b W D I e w : PTm n)
    (hp : Γ ⊢[PRAAx] prime a.p) (hd : Γ ⊢[PRAAx] le one D)
    (hb : Γ ⊢[PRAAx] le b a.N)
    (shape : Γ ⊢[PRAAx] setup (records a.records E V G C m a.Q b) a.records a.Q)
    (num : Γ ⊢[PRAAx] enough (histogram a V) a.counts a.Q a.N)
    (hw : Γ ⊢[PRAAx] le (filling a W V) w)
    (live : let T := records a.records E V G C m a.Q b
            let r := width a.records a.Q
            Γ ⊢[PRAAx] neg (coefficient (slotFilling b (sites T a.records a.Q)
              (targets T a.records a.Q) r) r (degree T a.records a.Q) e ≐ qzero)) :
    let T := records a.records E V G C m a.Q b
    let d := degree T a.records a.Q
    Γ ⊢[PRAAx] le (quo (pw a.p a.J*d + amount a b W zero I d e) (pw a.p a.J*D))
      (monus (shiftPrice a.p a.J D I d w a.cost) (filling a W V)) := by
  intro T d
  have pos := Common.pos_of_one_le (Common.one_le_mul _ _
    (pw_one_le (le_trans Common.one_le_two hp.andE₁) a.J) hd)
  have bound := residual_amount a E V G C m b W I e hb shape num live
  have h := Division.quo_mono pos (add_le_add_left (pw a.p a.J*d) bound)
  have paid := Common.add_le_add h hw
  have cap := Common.le_add_monus (Γ := Γ) (shiftPrice a.p a.J D I d w a.cost) (filling a W V)
  exact le_of_add_le_add_right (le_congr (.eqRefl _) (add_comm _ _) (le_trans paid cap))

#print axioms residual_amount
#print axioms residual_allowance

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.ReplayLinear
