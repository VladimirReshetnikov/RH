import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaInertPolynomialTests
import IPRADerivations.Algebra.FiniteSeries.QuadraticSeeds

/-! The inert polynomial criterion with a computed generator.
The residue exclusion for X² + δ determines the coordinates, the inverse
norm and both residue tests. The map and its derivative are still inputs. -/

set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Algebra
open Primes (prime)
open LeanProofs.IPRA.Algebra.PolynomialWords (noRoot noRoot_not_dvd)
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Algebra.DividedPowers
open DividedPowers.TableRing DividedPowers.OrdinaryRing
open HeckeColengthResidueSums (scalarVector)
open ModularArithmetic (primePowerInverse)
open TerminalJetExponential (inertDegree)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem inert_generator_tests (φ ψ : PTm 2) (p d S a b J r s x y α u₀ A B C h δ t P e w : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hd : Γ ⊢[PRAAx] le one d)
    (odd : Γ ⊢[PRAAx] rem p two ≐ one)
    (hb : Γ ⊢[PRAAx] neg (rem b p ≐ zero))
    (miss : Γ ⊢[PRAAx] noRoot p δ)
    (data :
      let q := pw p (d+d)
      let j := primePowerInverse p (d+d) b
      let D := inertDegree p
      let u := pred q * j
      let R := weightedRoot q p u
      Γ ⊢[PRAAx] splitCoeffMap φ ψ q D R S J r s x y ⋏ coeffLinear φ ψ q D R S J r s x y ⋏
        (le (p*p) d ⟶ primeSquareResidue p (d+d) D (inertDerivative p (d+d) D R S a)
          (actionScalar q D R S b)))
    (hA : Γ ⊢[PRAAx] entry A zero ≐ coeffZero (pw p (d+d)) J)
    (hB : Γ ⊢[PRAAx] entry B zero ≐ coeffUnit (pw p (d+d)) J r s)
    (cert :
      let q := pw p (d+d)
      let hq := le_trans hp.andE₁ (le_base_pw (le_trans hd (le_add_right d d)))
      let split := data.andE₁
      curvePolynomialCertificate ⟨q, J, r, s, d, hq, split.andE₁, split.andE₂.andE₁⟩
        (inst2 φ a x) (coeffZero q J) α u₀ A B C)
    (hα : let q := pw p (d+d)
      Γ ⊢[PRAAx] coeffMul q J r s (coeffUnit q J r s) α ≐ α)
    (sqα : let q := pw p (d+d)
      Γ ⊢[PRAAx] coeffMul q J r s α α ≐ coeffScale q J (pred q) (coeffScalar q J r s δ))
    (hP : Γ ⊢[PRAAx] entry P zero ≐ coeffUnit (pw p (d+d)) J r s)
    (norm : Γ ⊢[PRAAx] coeffScale (pw p (d+d)) J one (inst2 φ h x) ≐ inst2 φ h x)
    (he : let q := pw p (d+d)
      Γ ⊢[PRAAx] coeffScale q J (pred q) e ≐ coeffScale q J two w)
    (balance : let q := pw p (d+d)
      let H := inst2 φ h x
      Γ ⊢[PRAAx] coeffAdd q J (coeffScale q J p w)
        (coeffMul q J r s (coeffPower q J r s α two) H) ≐ coeffScale q J δ H)
    (test :
      let q := pw p (d+d)
      let hq := le_trans hp.andE₁ (le_base_pw (le_trans hd (le_add_right d d)))
      let split := data.andE₁
      let ctx : TableContext Γ := ⟨q, J, r, s, d, hq, split.andE₁, split.andE₂.andE₁⟩
      curveThetaTest ctx (inst2 φ a x) (coeffZero q J) α δ t P (ofTable ctx (jetConst q J d e))) :
    let q := pw p (d+d)
    let j := primePowerInverse p (d+d) b
    let D := inertDegree p
    let u := pred q * j
    let R := weightedRoot q p u
    let L := actionScalar q D R S
    let V := scalarVector q D (pred q) (L b)
    let X := MonicBasis.basis q D one
    let G := WordField.maximal p two (rem δ p)
    let l := rem G p
    let m := coef p G one
    let c := primePowerInverse p one (mixedNorm δ l m)
    let Z := linearSpeed q J r s l m α
    let z := coeffLift p (d+d) J r s Z
    let g := polynomialMapAction q J r s d (inst2 φ a x) u₀ A B C
    let E := inertCoordinate φ ψ p (d+d) D D d a J r s x y l m α g
    Γ ⊢[PRAAx] parameterPacket q p D D R S (L u) V ⋏ curveDilation p d D D R S V a ⋏
      integralTwist p (d+d) J r s d two z c
        (jetMap φ (succ d) x (curveSeries p (d+d) D R S X d a h)) ⋏
      inertLogResult p d R S V a h (inertLogCoefficient p d R S (L u) a E) := by
  intro q j D u R L V X G l m c Z z g E
  have hk := le_trans hd (le_add_right d d)
  ipra_rcases data as ⟨split,lin,deriv⟩
  have seeds := quadratic_seeds hp hk split.andE₁ split.andE₂.andE₁ miss hα sqα
  ipra_rcases seeds as ⟨hl,hm,hc,inv,residue,gen⟩
  exact inert_polynomial_tests φ ψ p d S a b J r s x y l m α c
    (inverseNormError p (d+d) J r s Z c) u₀ A B C h δ t P e w hp hd odd hb hc hl hm
    (.andI split (.andI lin (.andI residue (.andI gen deriv)))) hA hB cert hα sqα
    (noRoot_not_dvd (le_trans Common.one_le_two hp.andE₁) miss) inv hP norm he balance test

#print axioms inert_generator_tests

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
