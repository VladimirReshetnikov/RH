import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaRamifiedVelocity
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaScalar
import IPRADerivations.Algebra.FiniteSeries.LogWeightLeading
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaCurveScalarInput
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaFrobenius
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingVectorQuotient
import IPRADerivations.Algebra.FiniteAlgebra.PacketPowerQuotient

/-! # The exceptional inverse-velocity digit in the ramified branch

At the active row p the cleared velocity identity has one more
factor of p on the right. Since p+1 < 2d, it determines both
the exact quotient by p and the sign of its projection. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
export LeanProofs.IPRA.Algebra.FiniteAlgebra (packet_power_quotient)
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open Primes (prime)
open HeckeColengthResidueSums (scalarVector subst_scalarVector)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem ramified_omega_calibration (p d D R S U V a E : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (live : Γ ⊢[PRAAx] le p d)
    (packet : Γ ⊢[PRAAx] parameterPacket (pw p (d+d)) p D (pred p) R S U V)
    (dil : Γ ⊢[PRAAx] curveDilation p d D (pred p) R S V a)
    (he : Γ ⊢[PRAAx] jetVanish (pw p (d+d)) D (succ d) E two)
    (change : let q := pw p (d+d)
      Γ ⊢[PRAAx] curveParameter p (d+d) D (pred p) R S d a ≐
        evalJet q D R S d (succ d) (translatedCoordinate p (d+d) D R S d a)
          (coordinateGenerator q D R S d E)) :
    let q := pw p (d+d)
    let I := pred p
    let W := projectedOmega q D I R S d a E
    let A := monicMul q D R S (generatorPower q D R S I) (entry W I)
    let Ω := quotientVector p D A
    Γ ⊢[PRAAx] scalarVector q D p Ω ≐ scalarVector q D one A ⋏
      scalarVector p I one Ω ≐ scalarVector p I (pred p) (unit (monicPacket p I zero zero)) := by
  let k := d+d
  let q := pw p k
  let I := pred p
  let Y := dividedCurveParameter p d D I R S a
  have pos := le_trans Common.one_le_two hp.andE₁
  have hq := le_trans Common.one_le_two packet.andE₂.andE₁
  have div := packet.andE₂.andE₂.andE₁
  have hI := packet.andE₂.andE₂.andE₂.andE₂.andE₁
  have room : Γ ⊢[PRAAx] lt (succ p) (d+d) :=
    le_congr (by ipra_ring) (.eqRefl _) (Common.add_le_add live (le_trans hp.andE₁ live))
  have row := ramified_velocity_row p d D R S U V a E hp live packet dil he change
  have split := packet_power_quotient p k D I p _ _ hp room hI div row
  have idx := (Common.pos_of_one_le pos).eqSymm
  have red := parameter_first_projection q p D I R S U V d (succ I) Y _ packet
    (le_congr (.eqRefl _) idx.eqSymm hp.andE₁) (le_congr idx.eqSymm (.eqRefl _) live) dil.andE₂
  have hit := (scalar_right_congr p I one (entry_congr (.eqRefl Y) idx.eqSymm)).eqTrans red
  refine .andI split.andE₁ (split.andE₂.eqTrans ?_)
  refine (project_scale _ _ _ _ _ _ pos hq div hI).eqTrans ?_
  exact (scalar_right_congr _ _ _ hit).eqTrans
    (scalar_residue_congr _ _ _ _ _ pos (rem_pred_multiple p q pos hq div))

#print axioms ramified_omega_calibration

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
