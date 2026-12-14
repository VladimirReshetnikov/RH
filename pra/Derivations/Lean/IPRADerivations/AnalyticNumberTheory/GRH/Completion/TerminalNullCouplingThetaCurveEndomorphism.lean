import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaCurveParameter
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaEndomorphismParameter

/-! # The parameter equation on the computed curve

The isogeny condition concerns the residue class of one in the same
cleared four-coordinate table used by the theta and slope programs.
Its tangent and the lower bound on the nonlinear exponent follow. -/

set_option autoImplicit false
set_option maxHeartbeats 1850000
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

variable {n : ℕ} {Γ : List (Fm PTm n)}

def curveEndomorphism (p k D I R S d a P J m b W : PTm n) :=
  let q := pw p k
  let N := succ d
  let T := curveParameter p k D I R S d a
  I ≐ monus m one ⋏
    monicMul q D R S (unit (monicPacket q D R S)) P ≐ P ⋏
    monicMul q D R S J b ≐ unit (monicPacket q D R S) ⋏
    sumVector q D (monicMul q D R S P J) (generatorPower q D R S I) ≐ digitRows q D zero ⋏
    jetVanish q D N W (I+m) ⋏
    jetRescale q D R S N P T ≐ evalJet q D R S d N T (endomorphismSeries q D N P m b W)

theorem curve_unscaled_isogeny (p k D I R S U V d a P J m b W : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hd : Γ ⊢[PRAAx] le one d)
    (packet : Γ ⊢[PRAAx] parameterPacket (pw p k) p D I R S U V)
    (data : Γ ⊢[PRAAx] curveEndomorphism p k D I R S d a P J m b W) :
    let T := curveParameter p k D I R S d a
    Γ ⊢[PRAAx] unscaledIsogeny (pw p k) p D I R S d P J T m b W := by
  have dim := packet.andE₂.andE₂.andE₂.andE₂.andE₂
  have init := curve_parameter_initial p k D I R S d a hp packet.andE₂.andE₁
    (le_trans Common.one_le_two dim.andE₁) dim.andE₂.andE₁ hd
  unfold curveEndomorphism at data
  ipra_rcases data as ⟨width,fixed,inv,root,gap,eq⟩
  have wide := le_congr (.eqRefl one) width packet.andE₂.andE₂.andE₂.andE₁
  have pos := le_trans wide (Common.monus_le_self m one)
  have hm := le_trans (Common.succ_le_succ wide) (Common.monus_succ_lt m zero pos)
  ipra_rw [width] at root using [subst_sumVector,subst_generatorPower]
  exact .andI hm (.andI fixed (.andI inv (.andI root (.andI gap (.andI init.andE₁ (.andI init.andE₂ eq))))))

theorem curve_parameter_equation (p d D I R S U V a P J m b W : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hd : Γ ⊢[PRAAx] le one d)
    (packet : Γ ⊢[PRAAx] parameterPacket (pw p (d+d)) p D I R S U V)
    (data : Γ ⊢[PRAAx] curveEndomorphism p (d+d) D I R S d a P J m b W) :
    let q := pw p (d+d)
    let T := curveParameter p (d+d) D I R S d a
    let A := shiftRescale q D R S (succ d) (MonicBasis.basis q D one) T
    let Y := dividedParameter q p D d A
    Γ ⊢[PRAAx] A ≐ jetDilation q D (succ d) p Y ⋏
      parameterEquation q D I R S d Y (isogenyError q p D I R S V d Y m) m := by
  have eq := curve_unscaled_isogeny _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp hd packet data
  exact endomorphism_parameter _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp hd packet data.andE₁ eq

#print axioms curve_unscaled_isogeny
#print axioms curve_parameter_equation

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
