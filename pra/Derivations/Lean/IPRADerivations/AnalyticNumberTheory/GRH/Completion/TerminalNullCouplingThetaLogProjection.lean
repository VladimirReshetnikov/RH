import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaFunctionalSource
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaProjectWeights
import IPRADerivations.Algebra.FiniteSeries.LogWeightProjection

/-! # Projecting the logarithmic integral in the inert branch

Reduction keeps the initial coefficient times the (p+1)-st power
of the reduced parameter. Its parameter equation then identifies
this jet with the inert input series. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open Primes (prime)
open HeckeColengthResidueSums (scalarVector)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem project_log_outer_sum (p h D I R S U V d Y χ ω : PTm n)
    (packet : Γ ⊢[PRAAx] parameterPacket (pw p h) p D I R S U V) :
    let C := logOuter p h D R S U zero zero (entry χ (pred p)) (entry ω zero)
    Γ ⊢[PRAAx] projectJet p I (succ d) (logOuterSum p h D R S (succ d) d U Y χ ω) ≐
      jetAct p I zero zero (succ d) (scalarVector p I one C)
        (jetPower p I zero zero (succ d) (projectJet p I (succ d) Y) (p+one)) := by
  have hom := packet_hom _ _ _ _ _ _ _ _ packet
  have scale := scale_family_at _ _ _ _ _ _ p (packet_scales _ _ _ _ _ _ _ _ packet)
  refine (jet_map_log_outer_sum _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (le_trans Common.one_le_two packet.andE₁) hom scale).eqTrans ?_
  exact jet_act_congr _ _ _ _ _ (project_body _ _ _) (jet_power_congr _ _ _ _ _ (.eqRefl _) (succ_eq_add_one _))

theorem project_log_outer_raw (p h D I R S U V d Y W χ ω : PTm n)
    (hp : Γ ⊢[PRAAx] prime p)
    (packet : Γ ⊢[PRAAx] parameterPacket (pw p h) p D I R S U V)
    (par : Γ ⊢[PRAAx] parameterEquation (pw p h) D I R S d Y W (pw p two)) :
    let C := logOuter p h D R S U zero zero (entry χ (pred p)) (entry ω zero)
    Γ ⊢[PRAAx] projectJet p I (succ d) (logOuterSum p h D R S (succ d) d U Y χ ω) ≐
      CurveBranch.inert.rawSeries p I d (scalarVector p I one C) (unit (monicPacket p I zero zero)) := by
  have read := parameter_reduction p (pw p h) D I R S U V d two Y W hp packet Common.one_le_two par.andE₁ par.andE₂
  refine (project_log_outer_sum _ _ _ _ _ _ _ _ _ _ _ _ packet).eqTrans ?_
  exact jet_act_congr _ _ _ _ _ (.eqRefl _) (jet_power_congr _ _ _ _ _ read (succ_eq_add_one _).eqSymm)

#print axioms project_log_outer_sum
#print axioms project_log_outer_raw

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
