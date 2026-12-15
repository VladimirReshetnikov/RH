import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaInertSymmetry
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaClearedCurve
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaKernelScalar

/-! # The multiplication-by-p action in the inert case

Use the explicit integer multiplication polynomial. Test its first
surviving coefficient after projection. The symmetry over the
extension still has to be supplied. -/

set_option autoImplicit false
set_option maxHeartbeats 1860000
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
open ModularArithmetic (primePowerInverse prime_power_inverse)
open TerminalJetExponential (inertDegree inert_square)
open DividedPowers.OrdinaryRing (scalarAction)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem inert_scalar_equation (φ ψ : PTm 2) (p d S a b J r s x y Z c W g : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hd : Γ ⊢[PRAAx] le one d)
    (hb : Γ ⊢[PRAAx] neg (rem b p ≐ zero))
    (hc : Γ ⊢[PRAAx] neg (dvd p c))
    (data :
      let q := pw p (d+d)
      let j := primePowerInverse p (d+d) b
      let D := inertDegree p
      let u := pred q * j
      let R := weightedRoot q p u
      let f := scalarAction q D R S d a p
      let reduced := projectJet p D (succ d) f
      let z := coeffLift p (d+d) J r s Z
      let Y := jetMap φ (succ d) x (translatedCoordinate p (d+d) D R S d a)
      Γ ⊢[PRAAx] splitCoeffMap φ ψ q D R S J r s x y ⋏ coeffLinear φ ψ q D R S J r s x y ⋏
        inverseNormResidue p (d+d) J r s Z c W ⋏ primitiveResidue p (d+d) J r s z (pred (pw p two)) ⋏
        jetRescale q J r s (succ d) z Y ≐ evalJet q J r s d (succ d) Y g ⋏
        (lt (succ D) (succ d) ⟶ jetVanish p D (succ d) reduced (succ D) ⋏
          entry reduced (succ D) ≐ actionScalar p D zero zero b)) :
    let q := pw p (d+d)
    let j := primePowerInverse p (d+d) b
    let D := inertDegree p
    let u := pred q * j
    let R := weightedRoot q p u
    let L := actionScalar q D R S
    let V := scalarVector q D (pred q) (L b)
    Γ ⊢[PRAAx] parameterPacket q p D D R S (L u) V ⋏ curveDilation p d D D R S V a := by
  intro q j D u R L V
  have hk := le_trans hd (le_add_right d d)
  have hq := le_trans hp.andE₁ (le_base_pw hk)
  have hD := le_trans Common.one_le_two (MonicBasis.inert_degree p hp.andE₁)
  have hR := weighted_root_lt q p D u (le_trans Common.one_le_two hq) hD
  ipra_rcases data as ⟨split,lin,norm,gen,sym,test⟩
  have act := translated_scalar_action p (d+d) D R S d a p hp hq hD hR hd (le_trans Common.one_le_two hp.andE₁)
  exact inert_symmetry_equation φ ψ p d S a b (scalarAction q D R S d a p) J r s x y Z c W g hp hd hb hc
    (.andI split (.andI lin (.andI norm (.andI gen (.andI sym (.andI act test))))))

#print axioms inert_scalar_equation

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
