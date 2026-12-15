import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaCurveDilationIndex
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaRamifiedScalar
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaUnitAction
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaClearedCurve
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaFactorInputs
import IPRADerivations.Algebra.DividedPowers.CurveScalarTwist

/-! # The ramified packet, dilation and integral twist from the scalar seed

The same primitive class supplies the symmetry and the twist.
The quadratic correction h is arbitrary for this scalar identity. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.DividedPowers.Cleared (curve_scalar_twist)
open LeanProofs.IPRA.Algebra.FiniteSeries
open Primes (prime)
open HeckeColengthResidueSums (scalarVector)
open ModularArithmetic (primePowerInverse)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem ramified_dilation_twist (p d D R S V a h w : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hd : Γ ⊢[PRAAx] le one d)
    (hD : Γ ⊢[PRAAx] le one D) (hR : Γ ⊢[PRAAx] lt R (pw (pw p (d+d)) D))
    (width : Γ ⊢[PRAAx] le two (monus p one))
    (hw : Γ ⊢[PRAAx] neg (dvd p w))
    (gen : Γ ⊢[PRAAx] primitiveResidue p (d+d) D R S (primeLift p (d+d) D R S w) (pred (pw p one)))
    (dil : Γ ⊢[PRAAx] curveDilation p d D (monus p one) R S V a) :
    let X := MonicBasis.basis (pw p (d+d)) D one
    Γ ⊢[PRAAx] integralTwist p (d+d) D R S d one (primeLift p (d+d) D R S w) (inverseWeight p w)
      (curveSeries p (d+d) D R S X d a h) := by
  have hk := le_trans hd (le_add_right d d)
  have hq := le_trans hp.andE₁ (le_base_pw hk)
  have h3 : Γ ⊢[PRAAx] le (succ two) p :=
    le_congr (by ipra_ring) (eq_add_of_le (le_trans Common.one_le_two hp.andE₁)).eqSymm
      (add_le_add_left one width)
  have room : Γ ⊢[PRAAx] le (succ d) (d+d) :=
    le_congr (by ipra_ring) (.eqRefl _) (Common.add_le_add (le_refl d) hd)
  have seed := prime_orbit_seed p (d+d) D R S w hp hk hD hR hw gen
  have sym := translated_prime_lift p (d+d) D R S d a w hp hq hD hR hd hw
  have div := curve_symmetry_index _ _ _ _ _ _ _ _ _ _ hp hd hD hR dil seed sym
  exact curve_scalar_twist _ _ _ _ _ _ _ _ _ _ hp h3 hd room hD hR hw gen div

theorem ramified_scalar_twist (p d S a b f w h : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hd : Γ ⊢[PRAAx] le one d)
    (hb : Γ ⊢[PRAAx] neg (rem b p ≐ zero))
    (width : Γ ⊢[PRAAx] le two (monus p one))
    (hw : Γ ⊢[PRAAx] neg (dvd p w))
    (data :
      let q := pw p (d+d)
      let j := primePowerInverse p (d+d) b
      let I := monus p one
      let D := I+I
      let u := pred q * (j*j)
      let R := weightedRoot q p u
      let L := actionScalar q D R S
      let P := ramifiedAction q D I R S (L b)
      let Z := primeLift p (d+d) D R S w
      Γ ⊢[PRAAx] primitiveResidue p (d+d) D R S Z (pred (pw p one)) ⋏
        scalarCurveAction p (d+d) D I R S d a P b f) :
    let q := pw p (d+d)
    let j := primePowerInverse p (d+d) b
    let I := monus p one
    let D := I+I
    let u := pred q * (j*j)
    let R := weightedRoot q p u
    let L := actionScalar q D R S
    let P := ramifiedAction q D I R S (L b)
    let V := scalarVector q D (pred q) (monicMul q D R S (L b) (L b))
    let X := MonicBasis.basis q D one
    Γ ⊢[PRAAx] parameterPacket q p D I R S (L u) V ⋏
      monicMul q D R S P P ≐ scalarVector q D (pred q) (L p) ⋏
      curveDilation p d D I R S V a ⋏
      integralTwist p (d+d) D R S d one (primeLift p (d+d) D R S w) (inverseWeight p w)
        (curveSeries p (d+d) D R S X d a h) := by
  have both := ramified_scalar_equation p d S a b f w hp hd hb width hw data
  have dim := both.andE₁.andE₂.andE₂.andE₂.andE₂.andE₂
  have hD := le_trans Common.one_le_two dim.andE₁
  have hR := dim.andE₂.andE₁
  have dil := both.andE₂.andE₂
  exact .andI both.andE₁ (.andI both.andE₂.andE₁ (.andI dil
    (ramified_dilation_twist _ _ _ _ _ _ _ _ _ hp hd hD hR width hw data.andE₁ dil)))

#print axioms ramified_dilation_twist
#print axioms ramified_scalar_twist

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
