import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaInertCoordinate
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaInertLogData
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaInertResidue

/-! # One symmetry and one input test for both inert calculations

The orbit supplying the dilation gives the coordinate for the inverse
differential. The input test at p² also handles its exceptional row. -/

set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Algebra
open Primes (prime)
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open TerminalJetExponential (inertDegree inert_square subst_inertDegree)
open HeckeColengthResidueSums (scalarVector)
open ModularArithmetic (primePowerInverse)
open DividedPowers.OrdinaryRing

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem inert_input_log (φ ψ : PTm 2) (p d S a b J r s x y l m α c W g h : PTm n)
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
      let Y := translatedCoordinate p (d+d) J r s d (inst2 φ a x)
      Γ ⊢[PRAAx] splitCoeffMap φ ψ q D R S J r s x y ⋏ coeffLinear φ ψ q D R S J r s x y ⋏
        inverseNormResidue p (d+d) J r s Z c W ⋏ primitiveResidue p (d+d) J r s z (pred (pw p two)) ⋏
        jetRescale q J r s (succ d) α Y ≐ evalJet q J r s d (succ d) Y g ⋏
        curveInputTest p d D D R S a (actionScalar q D R S b)) :
    let q := pw p (d+d)
    let j := primePowerInverse p (d+d) b
    let D := inertDegree p
    let u := pred q * j
    let R := weightedRoot q p u
    let L := actionScalar q D R S
    let V := scalarVector q D (pred q) (L b)
    let E := inertCoordinate φ ψ p (d+d) D D d a J r s x y l m α g
    Γ ⊢[PRAAx] parameterPacket q p D D R S (L u) V ⋏ curveDilation p d D D R S V a ⋏
      inertLogResult p d R S V a h (inertLogCoefficient p d R S (L u) a E) := by
  intro q j D u R L V E
  have first := inert_input_equation φ ψ p d S a b J r s x y l m α c W g hp hd hb hc hl hm data
  have dim := first.andE₁.andE₂.andE₂.andE₂.andE₂.andE₂
  have hD := le_trans Common.one_le_two dim.andE₁
  ipra_rcases data as ⟨split,lin,norm,gen,sym,test⟩
  have coord := inert_coordinate_change φ ψ p (d+d) D D R S d a J r s x y l m α c W g
    hp (le_trans hd (le_add_right d d)) hD dim.andE₂.andE₁ hd (inert_square p hp) hc hl hm
    (.andI split (.andI lin (.andI norm (.andI gen sym))))
  exact .andI first.andE₁ (.andI first.andE₂ (inert_log_data p d R S (L u) V a h (L b) E hp
    (PhiLower.three_le_of_odd_prime hp odd) hd first.andE₁ first.andE₂ coord.andE₁ coord.andE₂ test))

theorem inert_derivative_log (φ ψ : PTm 2) (p d S a b J r s x y l m α c W g h : PTm n)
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
      let Y := translatedCoordinate p (d+d) J r s d (inst2 φ a x)
      Γ ⊢[PRAAx] splitCoeffMap φ ψ q D R S J r s x y ⋏ coeffLinear φ ψ q D R S J r s x y ⋏
        inverseNormResidue p (d+d) J r s Z c W ⋏ primitiveResidue p (d+d) J r s z (pred (pw p two)) ⋏
        jetRescale q J r s (succ d) α Y ≐ evalJet q J r s d (succ d) Y g ⋏
        (le (p*p) d ⟶ primeSquareResidue p (d+d) D (inertDerivative p (d+d) D R S a)
          (actionScalar q D R S b))) :
    let q := pw p (d+d)
    let j := primePowerInverse p (d+d) b
    let D := inertDegree p
    let u := pred q * j
    let R := weightedRoot q p u
    let L := actionScalar q D R S
    let V := scalarVector q D (pred q) (L b)
    let E := inertCoordinate φ ψ p (d+d) D D d a J r s x y l m α g
    Γ ⊢[PRAAx] parameterPacket q p D D R S (L u) V ⋏ curveDilation p d D D R S V a ⋏
      inertLogResult p d R S V a h (inertLogCoefficient p d R S (L u) a E) := by
  ipra_rcases data as ⟨split,lin,residue,gen,sym,deriv⟩
  refine inert_input_log φ ψ p d S a b J r s x y l m α c W g h hp hd odd hb hc hl hm
    (.andI split (.andI lin (.andI residue (.andI gen (.andI sym ?_)))))
  refine inert_input_of_derivative _ _ _ _ _ _ _ hp (.impI ?_)
  exact prime_square_input_of_residue _ _ _ _ _ hp.wk (deriv.wk.impE .hyp0)

#print axioms inert_input_log
#print axioms inert_derivative_log

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
