import IPRADerivations.Algebra.PolynomialWords.BinomialProjection
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingRamifiedRoot
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaShiftBasis

/-! The two signed binomial packets at precision p^(2d). -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open HeckeColengthResidueSums (scalarVector subst_scalarVector)
open TerminalJetExponential (inertDegree ramifiedDegree)
open MonicProjection (lowZero subst_lowZero low_signed_powers)

variable {n : ℕ} {Γ : List (Fm PTm n)}

export LeanProofs.IPRA.Algebra.FiniteSeries.MonicCoefficients (parameterPacket subst_parameterPacket)

open LeanProofs.IPRA.Algebra.FiniteSeries.MonicCoefficients (packet_of_parameter positive_packet)

/-- In the inert presentation X^D = p and the full width survives. -/
theorem inert_packet (p d S : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (hd : Γ ⊢[PRAAx] le one d) :
    let Q := pw p (d+d)
    let D := inertDegree p
    let R := rootOf Q p
    let U := unit (monicPacket Q D R S)
    Γ ⊢[PRAAx] parameterPacket Q p D D R S U U := by
  exact positive_packet p d _ S hp hd (MonicBasis.inert_degree p hp)

/-- In the ramified presentation X^D = −p and we keep the first p−1 coordinates. -/
theorem ramified_packet (p d S : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (hd : Γ ⊢[PRAAx] le one d) :
    let Q := pw p (d+d)
    let D := ramifiedDegree p
    let R := rootOf Q (monus Q p)
    let U := scalarVector Q D (monus Q one) (unit (monicPacket Q D R S))
    Γ ⊢[PRAAx] parameterPacket Q p D (monus p one) R S U U := by
  intro Q D R U
  have hk := le_trans hd (le_add_right d d)
  have hi := Common.one_le_monus_of_lt one p hp
  have hI : Γ ⊢[PRAAx] le (monus p one) D :=
    le_congr (Common.mul_one_right _) (.eqRefl _) (mul_le_mul_left _ Common.one_le_two)
  exact packet_of_parameter p (d+d) D _ R S U hp hk hi hI (MonicBasis.ramified_degree p hp)
    (low_signed_powers p (d+d) _ hp hk).andE₂ (MonicBasis.ramified_parameter p d S hp hd)

#print axioms subst_parameterPacket
#print axioms inert_packet
#print axioms ramified_packet

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
