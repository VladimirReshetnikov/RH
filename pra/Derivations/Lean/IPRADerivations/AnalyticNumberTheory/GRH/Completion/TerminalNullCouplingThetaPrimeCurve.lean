import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaScalarCurve
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaRamifiedSignedAction

/-! # The two prime cases from the original polynomial

Construct the root relation, both units, the linear multiplier and
the complementary factor data from a scalar nonzero modulo p.
The translated identities and the projected order and leading row
remain hypotheses in both cases. -/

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
open MonicProjection (low_binomial lowZero)
open ModularArithmetic (base_divides_power)
open BinomialReduction (relation_lt)
open TerminalJetExponential (inertDegree)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (dvd_self' dvd_mul' eq_of_dvd')
open ModularArithmetic (primePowerInverse prime_power_inverse)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem inert_curve_equation (p d S a b E f : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hd : Γ ⊢[PRAAx] le one d)
    (hb : Γ ⊢[PRAAx] neg (rem b p ≐ zero))
    (data :
      let q := pw p (d+d)
      let j := primePowerInverse p (d+d) b
      let D := inertDegree p
      let u := pred q * j
      let R := weightedRoot q p u
      let L := actionScalar q D R S
      Γ ⊢[PRAAx] scalarCurveData p (d+d) D D R S d a (L p) b E f) :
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
  have div := base_divides_power _ _ hp.andE₁ hk
  have inv := prime_power_inverse p (d+d) b hp hk hb
  have signed := inert_signed_action q p D S j b hp.andE₁ hq div (MonicBasis.inert_degree p hp.andE₁) inv
  exact .andI signed.andE₁ (scalar_curve_equation _ _ _ _ _ _ _ _ _ _ _ _ E f hp hd signed data)

theorem ramified_curve_equation (p d S a b E f : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hd : Γ ⊢[PRAAx] le one d)
    (hb : Γ ⊢[PRAAx] neg (rem b p ≐ zero))
    (width : Γ ⊢[PRAAx] le two (monus p one))
    (data :
      let q := pw p (d+d)
      let j := primePowerInverse p (d+d) b
      let I := monus p one
      let D := I+I
      let u := pred q * (j*j)
      let R := weightedRoot q p u
      let L := actionScalar q D R S
      let P := ramifiedAction q D I R S (L b)
      Γ ⊢[PRAAx] scalarCurveData p (d+d) D I R S d a P b E f) :
    let q := pw p (d+d)
    let j := primePowerInverse p (d+d) b
    let I := monus p one
    let D := I+I
    let u := pred q * (j*j)
    let R := weightedRoot q p u
    let L := actionScalar q D R S
    let P := ramifiedAction q D I R S (L b)
    let V := scalarVector q D (pred q) (monicMul q D R S (L b) (L b))
    Γ ⊢[PRAAx] parameterPacket q p D I R S (L u) V ⋏
      monicMul q D R S P P ≐ scalarVector q D (pred q) (L p) ⋏ curveDilation p d D I R S V a := by
  intro q j I D u R L P V
  have hk := le_trans hd (le_add_right d d)
  have hq := le_trans hp.andE₁ (le_base_pw hk)
  have div := base_divides_power _ _ hp.andE₁ hk
  have inv := prime_power_inverse p (d+d) b hp hk hb
  have pair := ramified_signed_action q p I S j b hp.andE₁ hq div width inv
  exact .andI pair.andE₁.andE₁ (.andI pair.andE₂
    (scalar_curve_equation _ _ _ _ _ _ _ _ _ _ _ _ E f hp hd pair.andE₁ data))

#print axioms inert_curve_equation
#print axioms ramified_curve_equation

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
