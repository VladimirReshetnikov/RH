import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaScalarInput
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaCurveResidueEquation
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaClearedCurve
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaKernelScalar

/-! # Transfer the input coefficient test to the translated curve

Only the coordinate change and one coefficient of the given
parameter need testing. The multiplication polynomial, its
conjugate and the projected row are computed in the proof. -/

set_option autoImplicit false
set_option maxHeartbeats 2150000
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

def curveInputTest (p d D I R S a B : PTm n) :=
  let T := curveParameter p (d+d) D I R S d a
  lt (succ I) (succ d) ⟶ scalarInputTest p (d+d) D (succ I) T B
ipra_subst curveInputTest [subst_scalarInputTest,subst_curveParameter]

theorem curve_scalar_input (p d D I R S U V a J B E : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hd : Γ ⊢[PRAAx] le one d)
    (signed : let q := pw p (d+d)
      Γ ⊢[PRAAx] signedAction q p D I R S U V (coeffScalar q D R S p) J B)
    (he : Γ ⊢[PRAAx] jetVanish (pw p (d+d)) D (succ d) E two)
    (change : let q := pw p (d+d)
      let Y := translatedCoordinate p (d+d) D R S d a
      Γ ⊢[PRAAx] curveParameter p (d+d) D I R S d a ≐ evalJet q D R S d (succ d) Y
        (coordinateGenerator q D R S d E))
    (test : Γ ⊢[PRAAx] curveInputTest p d D I R S a B) :
    Γ ⊢[PRAAx] curveDilation p d D I R S V a := by
  let k := d+d
  let q := pw p k
  let P := coeffScalar q D R S p
  let T := curveParameter p k D I R S d a
  let f := DividedPowers.OrdinaryRing.scalarAction q D R S d a p
  let g := coordinateAction q D R S d E f
  have packet := signed.andE₁
  have hq := packet.andE₂.andE₁
  have dim := packet.andE₂.andE₂.andE₂.andE₂.andE₂
  have hD := le_trans Common.one_le_two dim.andE₁
  have hR := dim.andE₂.andE₁
  have init := curve_parameter_initial p k D I R S d a hp hq hD hR hd
  have div := curve_parameter_divisible p k D I R S d a hp hq hD hR
  have supp : Γ ⊢[PRAAx] congruenceSupport q D (succ d) I one T :=
    congruence_part_support _ _ _ _ _ _
  have act := translated_scalar_action p k D R S d a p hp hq hD hR hd (le_trans Common.one_le_two hp.andE₁)
  have eq := curve_coordinate_action p k D I R S d a E P f hp hq hD hR hd he change act
  have row := scalar_input_row p d D I R S U V T g B hp hd packet signed.andE₂.andE₁
    init.andE₁ init.andE₂ div supp eq test
  exact residue_equation p d D I R S U V P J B T g hp hd signed init.andE₁ init.andE₂ div supp eq row

#print axioms curve_scalar_input

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
