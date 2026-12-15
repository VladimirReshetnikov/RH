import IPRADerivations.Algebra.DividedPowers.DescendedLinearOrbit
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaInertResidue
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaCurveTwistMap
import IPRADerivations.Algebra.DividedPowers.CurveMixedTwist

/-! # Both local conclusions with one symmetry speed

Use the action at α for both the filtered parameter and the
theta ratio. The lifted generator comes from l + mα in the
extension. The input test is over the base and can also be obtained
from a derivative congruence. -/

set_option autoImplicit false
set_option maxHeartbeats 3100000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.DividedPowers.Cleared (curve_mixed_twist jet_map_curve_index jet_map_curve_series)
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

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem inert_input_twist (φ ψ : PTm 2) (p d S a b J r s x y l m α c W g h δ t P e w : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hd : Γ ⊢[PRAAx] le one d)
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
        curveInputTest p d D D R S a (actionScalar q D R S b))
    (hα : let q := pw p (d+d)
      Γ ⊢[PRAAx] coeffMul q J r s (coeffUnit q J r s) α ≐ α)
    (sqα : let q := pw p (d+d)
      Γ ⊢[PRAAx] coeffMul q J r s α α ≐ coeffScale q J (pred q) (coeffScalar q J r s δ))
    (odd : Γ ⊢[PRAAx] rem p two ≐ one) (hδ : Γ ⊢[PRAAx] neg (dvd p δ))
    (inv : Γ ⊢[PRAAx] rem (c * mixedNorm δ l m) p ≐ one)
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
    let Z := linearSpeed q J r s l m α
    let z := coeffLift p (d+d) J r s Z
    Γ ⊢[PRAAx] parameterPacket q p D D R S (L u) V ⋏ curveDilation p d D D R S V a ⋏
      integralTwist p (d+d) J r s d two z c
        (jetMap φ (succ d) x (curveSeries p (d+d) D R S X d a h)) := by
  have both := inert_input_equation φ ψ p d S a b J r s x y l m α c W g hp hd hb hc hl hm data
  intro q j D u R L V X
  refine .andI both.andE₁ (.andI both.andE₂ ?_)
  have hk := le_trans hd (le_add_right d d)
  have hq := le_trans hp.andE₁ (le_base_pw hk)
  have hD := le_trans Common.one_le_two (MonicBasis.inert_degree p hp.andE₁)
  have hR := weighted_root_lt q p D u (le_trans Common.one_le_two hq) hD
  ipra_rcases data as ⟨split,lin,residue,gen,sym,_⟩
  let A := inst2 φ a x
  let Z := linearSpeed q J r s l m α
  let f := linearAction q J r s d A l m g
  let G := rescaleIteration q J r s d f (pw q (d+d))
  have hJ := split.andE₁
  have hr := split.andE₂.andE₁
  let z := coeffLift p (d+d) J r s Z
  have sym' := DividedPowers.Cleared.jet_map_linear_lift φ p (d+d) D R S d a J r s x l m α g
    hp hq hD hR hJ hr hd hl hm split.andE₂.andE₂.andE₁ sym
  have seed := square_orbit_seed p (d+d) J r s Z c W D hp hk hJ hr (inert_square p hp) hc residue gen
  have base := curve_index_descent φ ψ p d D D R S V a J r s x y z G hp hd hD hR both.andE₂
    split lin seed sym'
  have hom := split.andE₂.andE₂.andE₁
  have div := jet_map_curve_index φ p (d+d) D R S J r s x X d a hp (le_add_right d d) hq hD hR hJ hr hom base
  have room : Γ ⊢[PRAAx] le (succ d) (d+d) :=
    le_congr (by ipra_ring) (.eqRefl _) (Common.add_le_add (le_refl d) hd)
  ipra_rw [jet_map_curve_series φ p (d+d) D R S J r s x X d a h hq hD hR hJ hr hom]
    using [subst_integralTwist]
  exact curve_mixed_twist p (d+d) J r s _ d A _ α δ l m c t P e w hp hd room hJ hr div hα sqα
    odd hδ gen inv hP norm he balance test

theorem inert_mixed_twist (φ ψ : PTm 2) (p d S a b J r s x y l m α c W g h δ t P e w : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hd : Γ ⊢[PRAAx] le one d)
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
          (actionScalar q D R S b)))
    (hα : let q := pw p (d+d)
      Γ ⊢[PRAAx] coeffMul q J r s (coeffUnit q J r s) α ≐ α)
    (sqα : let q := pw p (d+d)
      Γ ⊢[PRAAx] coeffMul q J r s α α ≐ coeffScale q J (pred q) (coeffScalar q J r s δ))
    (odd : Γ ⊢[PRAAx] rem p two ≐ one) (hδ : Γ ⊢[PRAAx] neg (dvd p δ))
    (inv : Γ ⊢[PRAAx] rem (c * mixedNorm δ l m) p ≐ one)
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
    let Z := linearSpeed q J r s l m α
    let z := coeffLift p (d+d) J r s Z
    Γ ⊢[PRAAx] parameterPacket q p D D R S (L u) V ⋏ curveDilation p d D D R S V a ⋏
      integralTwist p (d+d) J r s d two z c
        (jetMap φ (succ d) x (curveSeries p (d+d) D R S X d a h)) := by
  ipra_rcases data as ⟨split,lin,residue,gen,sym,deriv⟩
  refine inert_input_twist φ ψ p d S a b J r s x y l m α c W g h δ t P e w hp hd hb hc hl hm
    (.andI split (.andI lin (.andI residue (.andI gen (.andI sym ?_)))))
    hα sqα odd hδ inv hP norm he balance test
  refine inert_input_of_derivative _ _ _ _ _ _ _ hp (.impI ?_)
  exact prime_square_input_of_residue _ _ _ _ _ hp.wk (deriv.wk.impE .hyp0)

#print axioms inert_input_twist
#print axioms inert_mixed_twist

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
