import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.Residue.BinomialProjection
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
open ModularArithmetic (base_divides_power)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The common hypotheses for projection and divisibility by X^I. -/
def parameterPacket (Q p D I R S U V : PTm n) :=
  le two p ⋏ le two Q ⋏ dvd p Q ⋏ le one I ⋏ le I D ⋏ le two D ⋏
    lt R (pw Q D) ⋏ lowZero p Q I R ⋏
    generatorPower Q D R S D ≐ scalarVector Q D p U ⋏
    monicMul Q D R S U V ≐ unit (monicPacket Q D R S)
ipra_subst parameterPacket [FactorVector.subst_dvd,subst_lowZero,subst_generatorPower,
  subst_scalarVector,subst_monicMul,subst_unit,subst_monicPacket]

private theorem packet_of_parameter (p k D I R S U : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hk : Γ ⊢[PRAAx] le one k)
    (hi : Γ ⊢[PRAAx] le one I) (hI : Γ ⊢[PRAAx] le I D) (hD : Γ ⊢[PRAAx] le two D)
    (low : Γ ⊢[PRAAx] lowZero p (pw p k) I R)
    (data : let Q := pw p k
      Γ ⊢[PRAAx] le one D ⋏ lt R (pw Q D) ⋏
        generatorPower Q D R S D ≐ scalarVector Q D p U ⋏
        monicMul Q D R S U U ≐ unit (monicPacket Q D R S)) :
    Γ ⊢[PRAAx] parameterPacket (pw p k) p D I R S U U := by
  have hQ := le_trans hp (le_base_pw hk)
  refine .andI hp (.andI hQ (.andI (base_divides_power _ _ hp hk) ?_))
  refine .andI hi (.andI hI (.andI hD ?_))
  exact .andI data.andE₂.andE₁ (.andI low data.andE₂.andE₂)

/-- In the inert presentation X^D = p and the full width survives. -/
theorem inert_packet (p d S : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (hd : Γ ⊢[PRAAx] le one d) :
    let Q := pw p (d+d)
    let D := inertDegree p
    let R := rootOf Q p
    let U := unit (monicPacket Q D R S)
    Γ ⊢[PRAAx] parameterPacket Q p D D R S U U := by
  intro Q D R U
  have hk := le_trans hd (le_add_right d d)
  have hD := MonicBasis.inert_degree p hp
  exact packet_of_parameter p (d+d) D D R S U hp hk (le_trans Common.one_le_two hD) (le_refl D) hD
    (low_signed_powers p (d+d) D hp hk).andE₁ (MonicBasis.parameter p d D S hp hd hD)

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
