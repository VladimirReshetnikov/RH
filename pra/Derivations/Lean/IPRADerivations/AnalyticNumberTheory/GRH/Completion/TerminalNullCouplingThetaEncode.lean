import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaTest
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingDegreeCongr
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingPowerCutoff

/-! Every list and prefactor of the prescribed total degree has a valid encoding. -/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open Primes (prime)
open MinorSubst (degreeWord degree_word_bound)
open TerminalFillingKronecker (labelRange substitutedExponent)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem power_range (p d M L A B k : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] couplingTotal p (chosenExponents M A L) B L + k ≐ d) :
    Γ ⊢[PRAAx] labelRange B L d :=
  power_labels p d (chosenExponents M A L) B L hp (le_congr (.eqRefl _) h (le_add_right _ _))

theorem encode (p r d U M L A B z k : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (ha : Γ ⊢[PRAAx] labelRange A L r) (hz : Γ ⊢[PRAAx] degreeWord d U z k)
    (h : Γ ⊢[PRAAx] couplingTotal p (chosenExponents M A L) B L + k ≐ d) :
    let E := substitutedExponent A r L
    let J := substitutedExponent B d L
    Γ ⊢[PRAAx] le L d ⋏ lt z (span d U) ⋏ valid p r d U M L E J z := by
  have len := coupling_bounds p d (chosenExponents M A L) B L hp
    (le_congr (.eqRefl _) h (le_add_right _ _))
  have word := degree_word_bound d U z k hz (le_congr (.eqRefl _) h (le_add_left _ _))
  have edges := list_encoding r L A ha
  have powers := list_encoding d L B (power_range p d M L A B k hp h)
  have eq := degree_congr p M _ _ A B L edges.andE₂ powers.andE₂
  exact .andI len.andE₁ (.andI word (.andI edges.andE₁ (.andI powers.andE₁
    ((congrAdd eq hz.andE₂).eqTrans h))))

#print axioms power_range
#print axioms encode

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
