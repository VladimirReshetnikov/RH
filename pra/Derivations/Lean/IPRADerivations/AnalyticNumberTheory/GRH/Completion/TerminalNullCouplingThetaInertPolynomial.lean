import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaInertResidue
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaClearedCurve
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaKernelScalar

/-! # Inert criterion from a rational map and a single derivative

The action at α is computed from A, B and C over the extension
ring. The degree p² congruence remains over the base ring. -/

set_option autoImplicit false
set_option maxHeartbeats 2400000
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
open DividedPowers.OrdinaryRing DividedPowers.TableRing

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem inert_polynomial_equation (φ ψ : PTm 2) (p d S a b J r s x y l m α c W u₀ A B C : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hd : Γ ⊢[PRAAx] le one d)
    (odd : Γ ⊢[PRAAx] rem p two ≐ one)
    (hb : Γ ⊢[PRAAx] neg (rem b p ≐ zero))
    (hc : Γ ⊢[PRAAx] neg (dvd p c))
    (hl : Γ ⊢[PRAAx] le one l) (hm : Γ ⊢[PRAAx] le one m)
    (data :
      let q := pw p (d+d)
      let j := primePowerInverse p (d+d) b
      let D := inertDegree p
      let u := pred q * j
      let R := weightedRoot q p u
      let Z := linearSpeed q J r s l m α
      let z := coeffLift p (d+d) J r s Z
      Γ ⊢[PRAAx] splitCoeffMap φ ψ q D R S J r s x y ⋏ coeffLinear φ ψ q D R S J r s x y ⋏
        inverseNormResidue p (d+d) J r s Z c W ⋏ primitiveResidue p (d+d) J r s z (pred (pw p two)) ⋏
        (le (p*p) d ⟶ primeSquareResidue p (d+d) D (inertDerivative p (d+d) D R S a)
          (actionScalar q D R S b)))
    (hA : Γ ⊢[PRAAx] entry A zero ≐ coeffZero (pw p (d+d)) J)
    (hB : Γ ⊢[PRAAx] entry B zero ≐ coeffUnit (pw p (d+d)) J r s)
    (cert :
      let q := pw p (d+d)
      let hq := le_trans hp.andE₁ (le_base_pw (le_trans hd (le_add_right d d)))
      let split := data.andE₁
      curvePolynomialCertificate ⟨q, J, r, s, d, hq, split.andE₁, split.andE₂.andE₁⟩
        (inst2 φ a x) (coeffZero q J) α u₀ A B C) :
    let q := pw p (d+d)
    let j := primePowerInverse p (d+d) b
    let D := inertDegree p
    let u := pred q * j
    let R := weightedRoot q p u
    let L := actionScalar q D R S
    let V := scalarVector q D (pred q) (L b)
    Γ ⊢[PRAAx] parameterPacket q p D D R S (L u) V ⋏ curveDilation p d D D R S V a := by
  intro q j D u R L V
  have hq := le_trans hp.andE₁ (le_base_pw (le_trans hd (le_add_right d d)))
  ipra_rcases data as ⟨split,lin,norm,gen,test⟩
  have act := translated_rational_action p (d+d) J r s d (inst2 φ a x) α u₀ A B C
    hp hq split.andE₁ split.andE₂.andE₁ hd odd hA hB cert
  exact inert_derivative_equation φ ψ p d S a b J r s x y l m α c W
    (polynomialMapAction q J r s d (inst2 φ a x) u₀ A B C) hp hd hb hc hl hm
    (.andI split (.andI lin (.andI norm (.andI gen (.andI act test)))))

#print axioms inert_polynomial_equation

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
