import IPRADerivations.Algebra.FiniteSeries.ScalarIsogeny
import IPRADerivations.Algebra.FiniteSeries.ScalarInputProjection
import IPRADerivations.Algebra.FiniteSeries.RescaledAction

/-! # An integral parameter from a scalar action

At precision p^(2d), assume the first possible nonlinear coefficient
passes the scalar test with unit b. Rescale at an arbitrary X with
X^I = −p/b. The support period I and algebra width D are independent. -/

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic (base_divides_power)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)

variable [Coefficients] [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients]
  [PackedMonicCoefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem scalar_action_parameter (p d D I R S X b j T g : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hd : Γ ⊢[PRAAx] le one d)
    (hD : Γ ⊢[PRAAx] le one D) (hR : Γ ⊢[PRAAx] lt R (pw (pw p (d+d)) D))
    (width : Γ ⊢[PRAAx] le two I)
    (inv : Γ ⊢[PRAAx] rem (j*b) (pw p (d+d)) ≐ one)
    (root : let q := pw p (d+d)
      Γ ⊢[PRAAx] coeffPower q D R S X I ≐ coeffScale q D p (coeffScalar q D R S (pred q * j)))
    (low : Γ ⊢[PRAAx] jetVanish (pw p (d+d)) D (succ d) T one)
    (tan : Γ ⊢[PRAAx] entry T one ≐ coeffScalar (pw p (d+d)) D R S p)
    (div : Γ ⊢[PRAAx] jetDivisible (pw p (d+d)) D p (succ d) T)
    (supp : Γ ⊢[PRAAx] congruenceSupport (pw p (d+d)) D (succ d) I one T)
    (eq : let q := pw p (d+d)
      Γ ⊢[PRAAx] jetRescale q D R S (succ d) (coeffScalar q D R S p) T ≐ evalJet q D R S d (succ d) T g)
    (test : let q := pw p (d+d)
      Γ ⊢[PRAAx] lt (succ I) (succ d) ⟶ scalarInputTest p (d+d) D (succ I) T (coeffScalar q D R S b)) :
    let q := pw p (d+d)
    let N := succ d
    let A := shiftRescale q D R S N X T
    let Y := dividedParameter q p D d A
    let Z := jetAdd q D N (indeterminateJet q D R S N) (jetPower q D R S N Y (succ I))
    Γ ⊢[PRAAx] A ≐ jetDilation q D N p Y ⋏ jetVanish q D N Y one ⋏
      Y ≐ jetAdd q D N Z (jetScale q D N p (fullKernelJet q p D N Y Z)) := by
  intro q N A Y Z
  let P := coeffScalar q D R S p
  let J := coeffScalar q D R S j
  let B := coeffScalar q D R S b
  have hk := le_trans hd (le_add_right d d)
  have room : Γ ⊢[PRAAx] lt d (d+d) := le_congr (by ipra_ring) (.eqRefl _) (Common.add_le_add (le_refl d) hd)
  have hq := le_trans hp.andE₁ (le_base_pw hk)
  have pos := le_trans Common.one_le_two hp.andE₁
  have hdvd := base_divides_power p (d+d) hp.andE₁ hk
  have row := projection_of_scalar_input_at p (d+d) d D I D R S T g B hp hd room hq
    hD (le_refl _) hR width low tan div supp eq test
  have assoc := (sum_congr q D (.eqRefl (coeffMul q D R S P J)) root).eqTrans
    (scalar_unit_opposite _ _ _ _ _ _ hq hD hR)
  have act := signed_isogeny_equation_at q p D I R S d X P J T g hd hq hD hR width
    (scalar_unit_fixed _ _ _ _ _ hq hD hR) assoc low tan div supp eq
  have hom := PackedMonicCoefficients.full_hom q p D R S S hq hp.andE₁ hdvd hD hR
  have kill := (congrInst2 projectBody root (.eqRefl (pairT p D))).eqTrans
    (project_modulus_scale _ _ _ _ _ pos (le_trans Common.one_le_two hq) hdvd (le_refl _))
  have red := project_scaled_endomorphism_at q p D I R S D _ S X J B N (succ I) (entry g (succ I))
    (congruenceTail q D N I g) pos hq hD hR hom kill (scalar_unit_fixed _ _ _ _ _ hq hD hR)
    (scalar_unit_inverse _ _ _ _ _ _ hq hD hR inv) (congruence_tail_vanish _ _ _ _ _) row
  exact scalar_isogeny_parameter p d D R S A _ (succ I) hp hd hD hR act
    (Common.succ_le_succ (le_trans Common.one_le_two width)) red

#print axioms scalar_action_parameter

end LeanProofs.IPRA.Algebra.FiniteSeries
