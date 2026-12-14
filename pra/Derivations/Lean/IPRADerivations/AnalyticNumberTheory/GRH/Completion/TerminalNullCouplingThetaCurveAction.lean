import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaCurveDivisibility
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaCurveEndomorphism
import IPRADerivations.Algebra.FiniteSeries.RescaleTangent

/-! # The parameter equation from an arbitrary outer series

Only the first nonlinear row is prescribed, and only when in range.
The projected curve, the sparse tail and the linear coefficient in
the substituted equation are recovered at the current precision. -/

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

def curveSubstitution (p k D I R S d a P J b g : PTm n) :=
  let q := pw p k
  let T := curveParameter p k D I R S d a
  le two I ⋏
    monicMul q D R S (unit (monicPacket q D R S)) P ≐ P ⋏
    monicMul q D R S J b ≐ unit (monicPacket q D R S) ⋏
    sumVector q D (monicMul q D R S P J) (generatorPower q D R S I) ≐ digitRows q D zero ⋏
    (lt (succ I) (succ d) ⟶ entry g (succ I) ≐ b) ⋏
    jetRescale q D R S (succ d) P T ≐ evalJet q D R S d (succ d) T g

theorem curve_endomorphism_of_substitution (p k D I R S U V d a P J b g : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hd : Γ ⊢[PRAAx] le one d)
    (packet : Γ ⊢[PRAAx] parameterPacket (pw p k) p D I R S U V)
    (data : Γ ⊢[PRAAx] curveSubstitution p k D I R S d a P J b g) :
    Γ ⊢[PRAAx] curveEndomorphism p k D I R S d a P J (succ I) b
      (congruenceTail (pw p k) D (succ d) I g) := by
  have hq := packet.andE₂.andE₁
  have dim := packet.andE₂.andE₂.andE₂.andE₂.andE₂
  have hD := le_trans Common.one_le_two dim.andE₁
  have hR := dim.andE₂.andE₁
  have init := curve_parameter_initial p k D I R S d a hp hq hD hR hd
  have div := curve_parameter_divisible p k D I R S d a hp hq hD hR
  unfold curveSubstitution at data
  ipra_rcases data as ⟨width,fixed,inv,root,row,eq⟩
  have size : Γ ⊢[PRAAx] I ≐ monus (succ I) one :=
    ((congrMonus (succ_eq_add_one I) (.eqRefl one)).eqTrans (add_monus I one)).eqSymm
  refine .andI size (.andI fixed (.andI inv (.andI root (.andI (congruence_tail_vanish _ _ _ _ _) ?_))))
  exact congruence_rescale_divisible _ _ _ _ _ _ _ _ _ _ _ _ hq hD hR hd (Common.succ_le_succ hd)
    width init.andE₁ init.andE₂ div (congruence_part_support _ _ _ _ _ _) row eq

theorem curve_substitution_equation (p d D I R S U V a P J b g : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hd : Γ ⊢[PRAAx] le one d)
    (packet : Γ ⊢[PRAAx] parameterPacket (pw p (d+d)) p D I R S U V)
    (data : Γ ⊢[PRAAx] curveSubstitution p (d+d) D I R S d a P J b g) :
    let q := pw p (d+d)
    let T := curveParameter p (d+d) D I R S d a
    let A := shiftRescale q D R S (succ d) (MonicBasis.basis q D one) T
    let Y := dividedParameter q p D d A
    Γ ⊢[PRAAx] A ≐ jetDilation q D (succ d) p Y ⋏
      parameterEquation q D I R S d Y (isogenyError q p D I R S V d Y (succ I)) (succ I) :=
  curve_parameter_equation _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp hd packet
    (curve_endomorphism_of_substitution _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp hd packet data)

#print axioms curve_endomorphism_of_substitution
#print axioms curve_substitution_equation

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
