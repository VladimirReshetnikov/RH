import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaParityBlock

/-! Substitution laws for the two signed Fourier families and their paired summands. -/

set_option autoImplicit false
set_option maxHeartbeats 105000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaParityCodes

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GapDecision (subst_zabs)
open TerminalVacuumJacobiSigmaCoordinates (subst_gaugeIndex subst_halfAddress)
open TerminalVacuumJacobiSigmaParityIndex (lane column frequency norm energy angle twist)
open TerminalVacuumJacobiSigmaParityWaves (mode denominator)
open TerminalVacuumJacobiSigmaParityPair (product frequencyTerm)
open TerminalVacuumJacobiSigmaParityBlock (block)
open TerminalVacuumJacobiSummand (subst_wave subst_phaseOrder subst_phaseIndex)
open TerminalVacuumJacobiTransitionName (subst_radialData)

variable {n : ℕ} {Γ : List (Fm PTm n)}

ipra_subst frequency [ZT.subst_add,ZT.subst_mul,ZT.subst_ofNat]
@[simp] theorem subst_norm {m : ℕ} (σ : Fin n → PTm m) (x : ZT n) :
    Syn.subst σ (TerminalVacuumJacobiSigmaParityIndex.norm x) =
      TerminalVacuumJacobiSigmaParityIndex.norm (x.subst σ) := by
  simp only [TerminalVacuumJacobiSigmaParityIndex.norm,PTm.subst_mul,subst_zabs]
ipra_subst energy [subst_norm,subst_frequency]
ipra_subst angle [subst_frequency,ZT.subst_add,ZT.subst_mul,ZT.subst_ofNat]
ipra_subst twist [subst_gaugeIndex,subst_halfAddress,subst_phaseIndex,ZT.subst_add]
ipra_subst denominator
ipra_subst mode [subst_denominator,TerminalVacuumJacobiNamedPhaseAdd.subst_data,
  subst_radialData,subst_phaseOrder]

@[simp] theorem subst_lane {m : ℕ} (σ : Fin n → PTm m) (odd : Bool) (x : ZT n) :
    (lane odd x).subst σ = lane odd (x.subst σ) := by
  cases odd <;> simp only [lane,Bool.false_eq_true,if_false,if_true,ZT.subst_add,ZT.subst_mul,ZT.subst_ofNat,one,two,PTm.subst_succ,PTm.subst_zero]

ipra_subst frequencyTerm [subst_mode,subst_energy,subst_angle,subst_lane]
ipra_subst product [TerminalVacuumJacobiSigmaParityWaves.pair,subst_mode,subst_norm,subst_wave,
  subst_twist,ZT.subst_add,ZT.subst_sub]
ipra_subst block [subst_product,column,Bool.false_eq_true,if_false,if_true,ZT.subst_add,ZT.subst_sub,ZT.subst_ofNat]



end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaParityCodes
