import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaCoordinateResidue

/-! # A criterion on the translated curve before changing coordinates

The two curve identities are tested at precision q. Only the image
of the original polynomial f in the quotient needs an order and
leading coefficient test. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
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

def curveResidueData (p k D I R S d a P B E f : PTm n) :=
  let q := pw p k
  let z := translatedCoordinate p k D R S d a
  let ev := evalJet q D R S d (succ d) z
  jetVanish q D (succ d) E two ⋏
    curveParameter p k D I R S d a ≐ ev (coordinateGenerator q D R S d E) ⋏
    jetRescale q D R S (succ d) P z ≐ ev f ⋏ actionResidue p I (succ d) f B

def curveDilation (p d D I R S V a : PTm n) :=
  let q := pw p (d+d)
  let T := curveParameter p (d+d) D I R S d a
  let A := shiftRescale q D R S (succ d) (MonicBasis.basis q D one) T
  let Y := dividedParameter q p D d A
  A ≐ jetDilation q D (succ d) p Y ⋏
    parameterEquation q D I R S d Y (isogenyError q p D I R S V d Y (succ I)) (succ I)

theorem curve_residue_equation (p d D I R S U V a P J B E f : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hd : Γ ⊢[PRAAx] le one d)
    (signed : Γ ⊢[PRAAx] signedAction (pw p (d+d)) p D I R S U V P J B)
    (data : Γ ⊢[PRAAx] curveResidueData p (d+d) D I R S d a P B E f) :
    Γ ⊢[PRAAx] curveDilation p d D I R S V a := by
  have packet := signed.andE₁
  have hq := packet.andE₂.andE₁
  have dim := packet.andE₂.andE₂.andE₂.andE₂.andE₂
  have hD := le_trans Common.one_le_two dim.andE₁
  have hR := dim.andE₂.andE₁
  unfold curveResidueData at data
  ipra_rcases data as ⟨he,change,act,row⟩
  have init := curve_parameter_initial p (d+d) D I R S d a hp hq hD hR hd
  have div := curve_parameter_divisible p (d+d) D I R S d a hp hq hD hR
  have eq := curve_coordinate_action p (d+d) D I R S d a E P f hp hq hD hR hd he change act
  exact residue_equation _ _ _ _ _ _ _ _ _ _ _ _ _ hp hd signed init.andE₁ init.andE₂ div
    (congruence_part_support _ _ _ _ _ _) eq (coordinate_residue _ _ _ _ _ _ _ _ _ _ _ _ packet hd he row)

#print axioms curve_residue_equation

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
