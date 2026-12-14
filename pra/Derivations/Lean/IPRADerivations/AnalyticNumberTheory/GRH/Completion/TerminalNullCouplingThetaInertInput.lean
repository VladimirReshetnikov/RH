import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaInertLinear
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaCurveScalarInput

/-! # The inert criterion with one test on the input series

Obtain the coordinate change from the lifted generator and compute
the action of multiplication by p. The only arithmetic test on the
curve itself reads its filtered parameter at degree p squared. -/

set_option autoImplicit false
set_option maxHeartbeats 2850000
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
open DividedPowers.OrdinaryRing

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem inert_input_equation (φ ψ : PTm 2) (p d S a b J r s x y l m α c W g : PTm n)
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
        curveInputTest p d D D R S a (actionScalar q D R S b)) :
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
  let A := inst2 φ a x
  let Z := linearSpeed q J r s l m α
  let h := linearAction q J r s d A l m g
  let G := rescaleIteration q J r s d h (pw q (d+d))
  have hJ := split.andE₁
  have hr := split.andE₂.andE₁
  have map := jet_map_translated_y φ p (d+d) D R S J r s x d a hq hD hR hJ hr split.andE₂.andE₂.andE₁
  have act := translated_linear_lift p (d+d) J r s d A l m α g hp hq hJ hr hd hl hm sym
  let z := coeffLift p (d+d) J r s Z
  let Y := translatedCoordinate p (d+d) D R S d a
  have sym' : Γ ⊢[PRAAx] jetRescale q J r s (succ d) z (jetMap φ (succ d) x Y) ≐
      evalJet q J r s d (succ d) (jetMap φ (succ d) x Y) G :=
    (jet_rescale_congr _ _ _ _ _ (.eqRefl _) map).eqTrans
      (act.eqTrans (eval_jet_congr _ _ _ _ _ _ map.eqSymm (.eqRefl _)))
  have seed := square_orbit_seed p (d+d) J r s Z c W D hp hk hJ hr (inert_square p hp) hc norm gen
  have init := translated_coordinate_initial p (d+d) D R S d a hp hq hD hR hd
  have div := translated_coordinate_divisible p (d+d) D R S d a hp hq hD hR
  have fix := translated_coordinate_fixed p (d+d) D R S d a hq hD hR
  have change := orbit_descent φ ψ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hq hJ hr hD hR
    split.andE₂.andE₂.andE₁ split.andE₂.andE₂.andE₂.andE₁ lin hd
    seed.andE₁ seed.andE₂.andE₁ seed.andE₂.andE₂ init.andE₁ init.andE₂ div fix sym'
  have signed := inert_signed_action q p D S j b hp.andE₁ hq
    (ModularArithmetic.base_divides_power _ _ hp.andE₁ hk) (MonicBasis.inert_degree p hp.andE₁)
    (prime_power_inverse p (d+d) b hp hk hb)
  let E := descendedOrbit ψ q D J r s y d z G D (primePowerInverse p (d+d) D)
  exact .andI signed.andE₁ (curve_scalar_input p d D D R S (L u) V a (L j) (L b) E hp hd signed
    change.andE₁ change.andE₂ test)

#print axioms inert_input_equation

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
