import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaInertPolynomialTests
import IPRADerivations.Algebra.DividedPowers.SepticThetaTest

/-! # The first three inert tests from the degree-seven coefficient tables

Use the same polynomial rows for the two certificates. The logarithmic
comparison needs no additional witness beyond the data for the twist. -/

set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Algebra
open Primes (prime)
open Fermat (subst_prime)
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Algebra.DividedPowers
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr sequence_congr_bounded sequence_eq_of_entries)
open DividedPowers.TableRing DividedPowers.OrdinaryRing
open HeckeColengthResidueSums (scalarVector)
open ModularArithmetic (primePowerInverse)
open TerminalJetExponential (inertDegree inert_square)
open DividedPowers.RationalMap
open LeanProofs.IPRA.PTm (num)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem inert_septic_tests (φ ψ : PTm 2) (p d S a b J r s x y l m α c W A B C h P e w : PTm n)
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
    (hα : let q := pw p (d+d)
      Γ ⊢[PRAAx] coeffMul q J r s (coeffUnit q J r s) α ≐ α)
    (sqα : let q := pw p (d+d)
      Γ ⊢[PRAAx] coeffMul q J r s α α ≐ coeffScale q J (pred q) (coeffScalar q J r s (num 7)))
    (hδ : Γ ⊢[PRAAx] neg (dvd p (num 7)))
    (inv : Γ ⊢[PRAAx] rem (c * mixedNorm (num 7) l m) p ≐ one)
    (hP : Γ ⊢[PRAAx] entry P zero ≐ coeffUnit (pw p (d+d)) J r s)
    (norm : Γ ⊢[PRAAx] coeffScale (pw p (d+d)) J one (inst2 φ h x) ≐ inst2 φ h x)
    (he : let q := pw p (d+d)
      Γ ⊢[PRAAx] coeffScale q J (pred q) e ≐ coeffScale q J two w)
    (balance : let q := pw p (d+d)
      let H := inst2 φ h x
      Γ ⊢[PRAAx] coeffAdd q J (coeffScale q J p w)
        (coeffMul q J r s (coeffPower q J r s α two) H) ≐ coeffScale q J (num 7) H)
    (rows :
      let q := pw p (d+d)
      let hq := le_trans hp.andE₁ (le_base_pw (le_trans hd (le_add_right d d)))
      let split := data.andE₁
      let ctx : TableContext Γ := ⟨q, J, r, s, d, hq, split.andE₁, split.andE₂.andE₁⟩
      let E z := ofTable ctx (jetConst q J d z)
      ∃ i k : Carrier ctx, i ^ 2 = -1 ∧ k ^ 2 = 7 ∧ E (inst2 φ a x) ^ 2 = 3 * k ∧
        E α = i * k ∧ 14 * E (coeffZero q J) + E e = 4 * k ∧
        (∀ j, j ≤ 12 → DividedPowers.TableRing.rowValue ctx A j = septicRowA k j) ∧
        (∀ j, j ≤ 12 → DividedPowers.TableRing.rowValue ctx B j = septicRowB k j) ∧
        (∀ j, j ≤ 12 → DividedPowers.TableRing.rowValue ctx C j = septicRowC i k j) ∧
        (∀ j, j ≤ 3 → DividedPowers.TableRing.rowValue ctx P j = septicRowP k j)) :
    let q := pw p (d+d)
    let j := primePowerInverse p (d+d) b
    let D := inertDegree p
    let u := pred q * j
    let R := weightedRoot q p u
    let L := actionScalar q D R S
    let V := scalarVector q D (pred q) (L b)
    let X := MonicBasis.basis q D one
    let Z := linearSpeed q J r s l m α
    let z := coeffLift p (d+d) J r s Z
    let g := polynomialMapAction q J r s d (inst2 φ a x) (num 11) A B C
    let E := inertCoordinate φ ψ p (d+d) D D d a J r s x y l m α g
    Γ ⊢[PRAAx] parameterPacket q p D D R S (L u) V ⋏ curveDilation p d D D R S V a ⋏
      integralTwist p (d+d) J r s d two z c
        (jetMap φ (succ d) x (curveSeries p (d+d) D R S X d a h)) ⋏
      inertLogResult p d R S V a h (inertLogCoefficient p d R S (L u) a E) := by
  let q := pw p (d+d)
  have hq := le_trans hp.andE₁ (le_base_pw (le_trans hd (le_add_right d d)))
  let split := data.andE₁
  let ctx : TableContext Γ := ⟨q, J, r, s, d, hq, split.andE₁, split.andE₂.andE₁⟩
  obtain ⟨i,k,hi,hk,ha,hz,hE,rA,rB,rC,rP⟩ := rows
  have cert := septic_certificate ctx (inst2 φ a x) (coeffZero q J) α A B C i k hi hk ha hz rA rB rC
  have test := septic_theta_test ctx (inst2 φ a x) (coeffZero q J) α A B C P i k
    (ofTable ctx (jetConst q J d e)) hi hk ha hz hE hA hB rA rB rC rP
  exact inert_polynomial_tests φ ψ p d S a b J r s x y l m α c W (num 11) A B C h (num 7) one
    P e w hp hd odd hb hc hl hm data hA hB cert hα sqα hδ inv hP norm he balance test

#print axioms inert_septic_tests

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
