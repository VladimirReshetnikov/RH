import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaUnscaledIsogeny
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaEndomorphismFactor
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaIsogenyData

/-! # Recover the divided parameter directly from the endomorphism

Use the leading unit and the two gaps at the original precision.
The complementary factor, the entire rescaled tail, the quotient
and the error in the lifted equation are all computed terms. -/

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

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem factor_of_endomorphism (q p D I R S U V d P J T m b W : PTm n)
    (packet : Γ ⊢[PRAAx] parameterPacket q p D I R S U V)
    (width : Γ ⊢[PRAAx] I ≐ monus m one)
    (data : Γ ⊢[PRAAx] unscaledIsogeny q p D I R S d P J T m b W) :
    Γ ⊢[PRAAx] isogenyFactor q p D I R S P (endomorphismComplement q D I R S V J) :=
  endomorphism_factor _ _ _ _ _ _ _ _ _ _ _ _ packet width data.andE₂.andE₁
    data.andE₂.andE₂.andE₁ data.andE₂.andE₂.andE₂.andE₁

theorem endomorphism_parameter (p d D I R S U V P J T m b W : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hd : Γ ⊢[PRAAx] le one d)
    (packet : Γ ⊢[PRAAx] parameterPacket (pw p (d+d)) p D I R S U V)
    (width : Γ ⊢[PRAAx] I ≐ monus m one)
    (data : Γ ⊢[PRAAx] unscaledIsogeny (pw p (d+d)) p D I R S d P J T m b W) :
    let q := pw p (d+d)
    let A := shiftRescale q D R S (succ d) (MonicBasis.basis q D one) T
    let Y := dividedParameter q p D d A
    Γ ⊢[PRAAx] A ≐ jetDilation q D (succ d) p Y ⋏
      parameterEquation q D I R S d Y (isogenyError q p D I R S V d Y m) m := by
  have factor := factor_of_endomorphism _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ packet width data
  have eq := unscaled_isogeny _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hd packet data
  exact .andI (isogeny_dilation _ _ _ _ _ _ _ _ _ _ _ _ hp packet factor eq.andE₁)
    (isogeny_parameter _ _ _ _ _ _ _ _ _ _ _ _ _ hp hd packet factor eq.andE₁ data.andE₁ eq.andE₂)

theorem isogeny_data_of_endomorphism (s : CurveBranch) (p d D I R S U V P J T b W a h C F : PTm n)
    (hd : Γ ⊢[PRAAx] le one d)
    (packet : Γ ⊢[PRAAx] parameterPacket (pw p (d+d)) p D I R S U V)
    (width : Γ ⊢[PRAAx] I ≐ monus (pw p s.step) one)
    (data : Γ ⊢[PRAAx] unscaledIsogeny (pw p (d+d)) p D I R S d P J T (pw p s.step) b W)
    (rows : let q := pw p (d+d)
      let A := shiftRescale q D R S (succ d) (MonicBasis.basis q D one) T
      let Y := dividedParameter q p D d A
      Γ ⊢[PRAAx] functionalRows s q p D R S P (slopeData p (d+d) D R S d a h) d
        (functionalSource s q p D I R S d C Y F)) :
    let q := pw p (d+d)
    let K := endomorphismComplement q D I R S V J
    let A := shiftRescale q D R S (succ d) (MonicBasis.basis q D one) T
    let E := scaledEndomorphism q D R S (succ d) J (pw p s.step) b W
    Γ ⊢[PRAAx] isogenyData s p d D I R S P K a h C A E F := by
  have factor := factor_of_endomorphism _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ packet width data
  have eq := unscaled_isogeny _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hd packet data
  exact .andI factor (.andI eq.andE₁ (.andI eq.andE₂ rows))

#print axioms factor_of_endomorphism
#print axioms endomorphism_parameter
#print axioms isogeny_data_of_endomorphism

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
