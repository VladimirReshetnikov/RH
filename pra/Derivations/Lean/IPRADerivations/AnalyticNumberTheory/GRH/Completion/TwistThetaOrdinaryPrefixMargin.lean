import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaTableMargin
import IPRADerivations.Core.LogicTactics

/-! Cancel the Gamma factor before paying the approximation of the
finite Mellin prefix to the original Taylor value. -/

set_option autoImplicit false
set_option maxHeartbeats 750000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaOrdinaryPrefixMargin

open_ipra
open LeanProofs.IPRA.Analysis
open ComplexLogarithmRemainder (normSq)
open GaussianRationalHorner (qmul positive_product)
open GaussianRationalL1 (rawGaussian rawDen raw_represents raw_den_positive)
open GaussianRationalLowerBounds (lower lower_from_representation)
open GaussianRationalLowerOrder (lower_mono)
open GaussianRationalLowerWithError (lower_after_error)
open GaussianRationalMetric (bounded distanceBounded bounded_of_cleared)
open TwistChoiceCount (gammaExponent)
open TwistThetaFixedMargin (marginAtWidth)
open TwistThetaMollifierMargin (mollifier_margin_ratio)
open TwistThetaTableMargin (tableErrorDen table_of_primitive_floor)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem bounded_or_lower (z A B : PTm n) (hB : Γ ⊢[PRAAx] le one B) :
    Γ ⊢[PRAAx] bounded z A B ⋎ lower z A B := by
  let a := rawGaussian z
  let E := rawDen z
  have hE := raw_den_positive (Γ := Γ) z
  have hRep := raw_represents (Γ := Γ) z
  ipra_rcases le_total ((B*B)*normSq a) ((A*A)*(E*E)) as small | large with [hE,hB,hRep]
  · exact .orI₁ (bounded_of_cleared z a E A B hE hB hRep small)
  · exact .orI₂ (lower_from_representation z a E A B hE hB hRep large)

def prefixErrorDen (q W h : PTm n) : PTm n :=
  num 12*pw two (gammaExponent h)*(((q*W)*(q*W))+num 3)

def prefixRawDen (q W h : PTm n) : PTm n := num 16*prefixErrorDen q W h

/-- A stronger product reserve leaves one twelfth of the natural
margin scale to transfer the finite prefix to the literal Taylor name. -/
theorem literal_table_after_prefix
    (g p l m correction tableValue q W h : PTm n)
    (threshold : Γ ⊢[PRAAx] le (num 100*pw two (two*gammaExponent h)) ((q*W)*(q*W)))
    (gamma : Γ ⊢[PRAAx] lower g one (pw two (gammaExponent h)))
    (mollifier : Γ ⊢[PRAAx] bounded m ((q*W)*(q*W)+num 3) one)
    (product : Γ ⊢[PRAAx] lower p one one ⋎
      distanceBounded (qmul g (qmul p m)) (qmul g g) (num 16) ((q*W)*(q*W)))
    (tail : Γ ⊢[PRAAx] distanceBounded p l one (prefixErrorDen q W h))
    (factors : Γ ⊢[PRAAx] lower correction one (pw two (two*q)))
    (tableError : Γ ⊢[PRAAx] distanceBounded (qmul l correction) tableValue one (tableErrorDen q W h)) :
    Γ ⊢[PRAAx] lower tableValue (num 4) (marginAtWidth q W h) := by
  let B := pw two (gammaExponent h)
  let S := (q*W)*(q*W)
  let A := S+num 3
  let Q := prefixErrorDen q W h
  let D := (num 5+one)*B*A
  let W₀ := num 4*B*A
  have hB : Γ ⊢[PRAAx] le one B := by ipra_pos using [B]
  have hA : Γ ⊢[PRAAx] le one A := by ipra_pos using [A]
  have hS : Γ ⊢[PRAAx] le one S := le_trans (by ipra_pos) threshold
  have hD : Γ ⊢[PRAAx] le one D := by ipra_pos with [hB,hA] using [D]
  have hQ : Γ ⊢[PRAAx] le one Q := by ipra_pos with [hB,hA] using [Q,prefixErrorDen]
  have hW₀ : Γ ⊢[PRAAx] le one W₀ := by ipra_pos with [hB,hA] using [W₀]
  have scale : Γ ⊢[PRAAx] le ((num 5+one)*(B*B)*num 16) S := by
    have cap : Γ ⊢[PRAAx] le ((num 5+one)*(B*B)*num 16) (num 100*(B*B)) :=
      le_of_eq_add (d := num 4*(B*B)) (by ipra_ring)
    exact le_trans cap (le_congr
      (congrMul (.eqRefl _) (Common.pw_double two (gammaExponent h))) (.eqRefl _) threshold)
  have estimate : Γ ⊢[PRAAx] lower p (num 5) D := by
    refine .orE product ?_ ?_
    · let Δ := lower p one one :: Γ
      have hBA : Δ ⊢[PRAAx] le one (B*A) := positive_product B A hB.wk hA.wk
      have six : Δ ⊢[PRAAx] le (num 5+one) D :=
        le_congr (Common.mul_one_right _) (mul_assoc (num 5+one) B A).eqSymm
          (mul_le_mul_left (num 5+one) hBA)
      have fit : Δ ⊢[PRAAx] le (num 5*one) (one*D) :=
        le_congr (Common.mul_one_right _).eqSymm (one_mul D).eqSymm
          (le_trans (le_add_right (num 5) one) six)
      exact lower_mono p one one (num 5) D (le_refl one) hD.wk fit Prf.hyp0
    · exact mollifier_margin_ratio g p m B A (num 16) S (num 5) hB.wk hA.wk hS.wk
        gamma.wk mollifier.wk Prf.hyp0 scale.wk
  have raise : Γ ⊢[PRAAx] le ((num 9+one)*D) (num 5*Q) :=
    le_of_eq_add (d := zero) (by dsimp only [D,Q,prefixErrorDen,B,A,S]; ipra_ring)
  have atQ := lower_mono p (num 5) D (num 9+one) Q hD hQ raise estimate
  have lowerL := lower_after_error p l (num 9) one Q (le_refl one) hQ atQ tail
  have back : Γ ⊢[PRAAx] le (num 3*Q) (num 9*W₀) :=
    le_of_eq_add (d := zero) (by dsimp only [W₀,Q,prefixErrorDen,B,A,S]; ipra_ring)
  exact table_of_primitive_floor l correction tableValue q W h
    (lower_mono l (num 9) Q (num 3) W₀ hQ hW₀ back lowerL) factors tableError

#print axioms literal_table_after_prefix

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaOrdinaryPrefixMargin
