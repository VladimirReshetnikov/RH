import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaRamifiedLogReduction
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaRamifiedOuterOff
import IPRADerivations.Algebra.FiniteSeries.RamifiedLogShort

/-! # Ramified projection before the first high row

Through degree p the two projected powers and the projected integral
vanish independently. Their comparison therefore holds for every
quadratic coefficient, without reading a row at degree p. -/

set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open Primes (prime)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem ramified_high_projection_short (p I d A Y : PTm n)
    (hp : Γ ⊢[PRAAx] le one p) (small : Γ ⊢[PRAAx] le d p)
    (low : Γ ⊢[PRAAx] jetVanish p I (succ d) Y one) :
    Γ ⊢[PRAAx] ramifiedHighProjection p I d A Y ≐ jetZero p I (succ d) := by
  have left := le_congr (.eqRefl _) (succ_eq_add_one _) (Common.succ_le_succ small)
  have right : Γ ⊢[PRAAx] le (succ d) (two*p) := by ipra_le! with [hp,small]
  refine (jet_add_congr _ _ _ (jet_act_power_out _ _ _ _ _ _ _ _ low left)
    (jet_act_power_out _ _ _ _ _ _ _ _ low right)).eqTrans ?_
  exact jet_add_zero_zero _ _ _

theorem project_ramified_outer_zero (p h D I R S U V d Y χ ω : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (h₃ : Γ ⊢[PRAAx] le (succ two) p)
    (packet : Γ ⊢[PRAAx] parameterPacket (pw p h) p D I R S U V)
    (small : Γ ⊢[PRAAx] le d p) (low : Γ ⊢[PRAAx] jetVanish (pw p h) D (succ d) Y one) :
    let ρ := generatorPower (pw p h) D R S I
    Γ ⊢[PRAAx] projectJet p I (succ d) (ramifiedOuterSum p h D R S (succ d) d ρ U V Y χ ω) ≐
      jetZero p I (succ d) := by
  have hom := packet_hom p (pw p h) D I R S U V packet
  unfold parameterPacket at packet
  ipra_rcases packet as ⟨pos,hq,div,_,hi,hD,hR,_,root,_⟩
  refine jet_map_ramified_outer_short _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp h₃
    (le_trans Common.one_le_two hD) hom ?_ (Common.succ_le_succ small) low
  exact (project_body _ _ _).eqTrans (project_generator_power _ _ _ _ _ _ _ pos hq div hi hD hR root)

theorem project_ramified_outer_short (p h D I R S U V d Y χ ω A : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (h₃ : Γ ⊢[PRAAx] le (succ two) p)
    (packet : Γ ⊢[PRAAx] parameterPacket (pw p h) p D I R S U V)
    (small : Γ ⊢[PRAAx] le d p) (low : Γ ⊢[PRAAx] jetVanish (pw p h) D (succ d) Y one) :
    let ρ := generatorPower (pw p h) D R S I
    Γ ⊢[PRAAx] projectJet p I (succ d) (ramifiedOuterSum p h D R S (succ d) d ρ U V Y χ ω) ≐
      ramifiedHighProjection p I d A (projectJet p I (succ d) Y) := by
  have hom := packet_hom p (pw p h) D I R S U V packet
  have vanish := jet_map_vanish _ _ _ _ _ _ _ _ _ _ _ _ _ hom low
  exact (project_ramified_outer_zero _ _ _ _ _ _ _ _ _ _ _ _ hp h₃ packet small low).eqTrans
    (ramified_high_projection_short _ _ _ _ _ (le_trans Common.one_le_two hp.andE₁) small vanish).eqSymm

#print axioms ramified_high_projection_short
#print axioms project_ramified_outer_zero
#print axioms project_ramified_outer_short

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
