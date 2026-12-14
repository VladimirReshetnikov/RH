import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaIsogenyStep
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaIsogenyLinear
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaProjectRow
import IPRADerivations.Algebra.FiniteSeries.EvaluationMap
import IPRADerivations.Algebra.FiniteSeries.EvaluationTruncatedPower

/-! # Projection of the higher terms of the divided parameter

After the exact dilation identity is known, apply the coefficient
calculation again at each degree. The nonlinear series reduces to
one monomial and hence gives a power of the projected parameter. -/

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Algebra
open Primes (prime)
open Fermat (subst_prime)
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr sequence_congr_bounded sequence_eq_of_entries)
open HeckeColengthResidueSums (scalarVector subst_scalarVector)
open HeckeColengthResidueScalar (scalar_vector_multiply)
open TerminalRowMultiplicity (digitRows subst_digitRows)
open HeckeColengthResidueAdd (sumVector subst_sumVector)
open LeanProofs.IPRA.Foundations.SequencePrefix (sameThrough same_through_induct same_through_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem project_parameter_power (q p D I R S U V d Y E m : PTm n)
    (packet : Γ ⊢[PRAAx] parameterPacket q p D I R S U V)
    (low : Γ ⊢[PRAAx] jetVanish q D (succ d) Y one)
    (red : Γ ⊢[PRAAx] projectJet p I (succ d) E ≐
      jetMonomial p I (succ d) m (unit (monicPacket p I zero zero))) :
    Γ ⊢[PRAAx] projectJet p I (succ d) (evalJet q D R S d (succ d) Y E) ≐
      jetPower p I zero zero (succ d) (projectJet p I (succ d) Y) m := by
  have hom := packet_hom _ _ _ _ _ _ _ _ packet
  refine (jet_map_eval _ _ _ _ _ _ _ _ _ _ _ _ _ _ hom).eqTrans ?_
  refine (eval_jet_congr _ _ _ _ _ _ (.eqRefl _) red).eqTrans ?_
  exact eval_jet_monomial_truncated _ _ _ _ _ _ _ packet.andE₁ packet.andE₂.andE₂.andE₂.andE₁
    (pw_one_le (le_trans Common.one_le_two packet.andE₁) I)
    (jet_map_vanish _ _ _ _ _ _ _ _ _ _ _ _ _ hom low)

theorem isogeny_project_at (p d D I R S U V P K A E Y j : PTm n)
    (hp : Γ ⊢[PRAAx] prime p)
    (packet : Γ ⊢[PRAAx] parameterPacket (pw p (d+d)) p D I R S U V)
    (factor : Γ ⊢[PRAAx] isogenyFactor (pw p (d+d)) p D I R S P K)
    (eq : Γ ⊢[PRAAx] isogenyEquation (pw p (d+d)) p D R S d P A E)
    (dil : Γ ⊢[PRAAx] A ≐ jetDilation (pw p (d+d)) D (succ d) p Y)
    (y : Γ ⊢[PRAAx] Y ≐ dividedParameter (pw p (d+d)) p D d A)
    (hj : Γ ⊢[PRAAx] lt j (succ d)) (high : Γ ⊢[PRAAx] le two j) :
    Γ ⊢[PRAAx] entry (projectJet p I (succ d) Y) j ≐ entry (projectJet p I (succ d)
      (evalJet (pw p (d+d)) D R S d (succ d) Y E)) j := by
  let Z := jetDilation (pw p (d+d)) D (succ d) p (dividedParameter (pw p (d+d)) p D d A)
  ipra_rw [y] at dil using [subst_jetDilation]
  have prior : Γ ⊢[PRAAx] sameThrough A Z (pred j) := by
    unfold sameThrough Z
    ipra_enter [_hi] with [dil] using [subst_entry,subst_jetDilation,subst_dividedParameter,pw]
    exact entry_congr dil (.eqRefl _)
  have pos := Common.pos_of_one_le (le_trans Common.one_le_two high)
  have prev := Common.le_of_lt_succ (a := one) (le_congr (.eqRefl _) pos high)
  have room := Common.le_of_lt_succ (lt_congr pos (.eqRefl _) hj)
  ipra_rw [y,pos] using [subst_projectJet,subst_evalJet,subst_entry]
  exact (isogeny_step _ _ _ _ _ _ _ _ _ _ _ _ _ hp packet factor eq prev room prior).andE₂

theorem project_zero_add (p I N A : PTm n) (hp : Γ ⊢[PRAAx] le one p) :
    let B := projectJet p I N A
    Γ ⊢[PRAAx] jetAdd p I N (jetZero p I N) B ≐ B := by
  intro B
  unfold B
  refine sequence_eq_of_entries _ _ _ _ _ ?_
  ipra_enter [hi] with [hp] using [subst_jetAdd,subst_jetZero,subst_projectJet]
  refine (jet_add_at _ _ _ _ _ _ hi).eqTrans ?_
  refine (sum_congr _ _ (jet_zero_at _ _ _ _ hi) (project_jet_at _ _ _ _ _ hi)).eqTrans ?_
  exact (zero_scalar _ _ _ _ hp).eqTrans (project_jet_at _ _ _ _ _ hi).eqSymm

#print axioms project_parameter_power
#print axioms isogeny_project_at
#print axioms project_zero_add

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
