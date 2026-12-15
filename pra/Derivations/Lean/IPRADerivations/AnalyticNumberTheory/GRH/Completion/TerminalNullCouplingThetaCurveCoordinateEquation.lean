import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaClearedCurve
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaKernelScalar
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaCurveAction

/-! # Derive the parameter equation from the translated coordinate

The action on the full curve and a change of coordinate determine
the outer polynomial. The only row of this polynomial tested
separately is degree I+1, whenever present. -/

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

def curveCoordinateData (p k D I R S d a P J b E f : PTm n) :=
  let q := pw p k
  let Y := translatedCoordinate p k D R S d a
  let ev := evalJet q D R S d (succ d) Y
  let g := coordinateAction q D R S d E f
  le two I ⋏
    monicMul q D R S (unit (monicPacket q D R S)) P ≐ P ⋏
    monicMul q D R S J b ≐ unit (monicPacket q D R S) ⋏
    sumVector q D (monicMul q D R S P J) (generatorPower q D R S I) ≐ digitRows q D zero ⋏
    (lt (succ I) (succ d) ⟶ entry g (succ I) ≐ b) ⋏
    jetVanish q D (succ d) E two ⋏
    curveParameter p k D I R S d a ≐ ev (coordinateGenerator q D R S d E) ⋏
    jetRescale q D R S (succ d) P Y ≐ ev f

theorem curve_substitution_of_coordinate (p k D I R S U V d a P J b E f : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hd : Γ ⊢[PRAAx] le one d)
    (packet : Γ ⊢[PRAAx] parameterPacket (pw p k) p D I R S U V)
    (data : Γ ⊢[PRAAx] curveCoordinateData p k D I R S d a P J b E f) :
    Γ ⊢[PRAAx] curveSubstitution p k D I R S d a P J b
      (coordinateAction (pw p k) D R S d E f) := by
  have dim := packet.andE₂.andE₂.andE₂.andE₂.andE₂
  have hD := le_trans Common.one_le_two dim.andE₁
  unfold curveCoordinateData at data
  ipra_rcases data as ⟨width,fixed,inv,root,row,he,change,act⟩
  refine .andI width (.andI fixed (.andI inv (.andI root (.andI row ?_))))
  exact curve_coordinate_action p k D I R S d a E P f hp packet.andE₂.andE₁ hD dim.andE₂.andE₁ hd he change act

theorem curve_coordinate_equation (p d D I R S U V a P J b E f : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hd : Γ ⊢[PRAAx] le one d)
    (packet : Γ ⊢[PRAAx] parameterPacket (pw p (d+d)) p D I R S U V)
    (data : Γ ⊢[PRAAx] curveCoordinateData p (d+d) D I R S d a P J b E f) :
    let q := pw p (d+d)
    let T := curveParameter p (d+d) D I R S d a
    let A := shiftRescale q D R S (succ d) (MonicBasis.basis q D one) T
    let Y := dividedParameter q p D d A
    Γ ⊢[PRAAx] A ≐ jetDilation q D (succ d) p Y ⋏
      parameterEquation q D I R S d Y (isogenyError q p D I R S V d Y (succ I)) (succ I) :=
  curve_substitution_equation _ _ _ _ _ _ _ _ _ _ _ _ _ hp hd packet
    (curve_substitution_of_coordinate _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp hd packet data)

#print axioms curve_substitution_of_coordinate
#print axioms curve_coordinate_equation

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
