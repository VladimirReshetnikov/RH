import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.RationalLogarithmCappedPower
import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.RationalLogarithmCeiling
import IPRADerivations.Analysis.RationalArithmetic.Representations.RationalPositiveCover

/-! # Allocate a signed logarithm budget across equal factors

Given a known multiplier x, compute a positive allowance R so that
(xR)^r fits the ceiling at c/D. Divide the signed budget downwards,
round the logarithm of the multiplier upwards, and hold one tick
back for the exponential ceiling. -/

set_option autoImplicit false
set_option maxHeartbeats 880000
set_option maxRecDepth 8000

namespace LeanProofs.IPRA.Analysis.RationalLogarithmRate

open_ipra
open LeanProofs.IPRA.Foundations.GapDecision (zabs zabs_ofNat)
open LeanProofs.IPRA.Foundations.SignedFloor (zfloor zfloor_bounds)
open GaussianPositiveRealArithmetic (sign)
open GaussianRationalL1 (nonnegative_of_representation)
open GaussianRationalMetric (bounded subst_bounded)
open GaussianRationalReciprocal (bounded_product)
open RationalArgmin (rationalLE)
open RationalArithmetic (multiply)
open RationalGaussianEmbedding (embed bounded_embed_iff exact_bound embed_multiply)
open RationalIntegerNormalization (normalize normalize_preserves_value)
open RationalSupMetric (numeratorOf)

variable {n : ℕ} {Γ : List (Fm PTm n)} {D r : PTm n}

private theorem cover (x : PTm n) :
    Γ ⊢[PRAAx] bounded (embed x) (RationalPositiveCover.top x) (RationalPositiveCover.bottom x) := by
  apply (bounded_embed_iff x _ (RationalPositiveCover.positive x).andE₂).iffMpr
  ipra_cases lt_or_le zero (zabs (numeratorOf x)) as [pos,absent]
  · have e := RationalPositiveCover.positive_parts pos
    ipra_rw [e.andE₁,e.andE₂]
    exact le_refl _
  · ipra_rw [le_antisymm absent (zero_le _),zero_mul _]
    exact zero_le _

def remaining (x D r : PTm n) (c : ZT n) :=
  let A := RationalPositiveCover.top x
  let B := RationalPositiveCover.bottom x
  zfloor c r - rounded A B (D*(A+B)) D - ZT.ofNat one

def allowance (x D r : PTm n) (c : ZT n) :=
  let a := remaining x D r c
  normalize (ZT.ofNat (top D a)) (bottom D a)

theorem allowance_spec (x : PTm n) (c : ZT n) (hd : Γ ⊢[PRAAx] le one D)
    (hr : Γ ⊢[PRAAx] le one r) :
    let R := allowance x D r c
    Γ ⊢[PRAAx] sign R ⋏ rationalLE (RationalScalarPowerGaussianEmbedding.power (multiply x R) r)
      (normalize (ZT.ofNat (top D c)) (bottom D c)) := by
  intro R
  let A := RationalPositiveCover.top x
  let B := RationalPositiveCover.bottom x
  let a := remaining x D r c
  have pos := RationalPositiveCover.positive (Γ := Γ) x
  have hx := under_rounded (D*(A+B)) pos.andE₁ pos.andE₂ hd
  have hy := paid D a hd
  have hb := hy.andE₁.andE₂
  have rep : Γ ⊢[PRAAx] RationalArithmetic.represents R (ZT.ofNat (top D a)) (bottom D a) :=
    normalize_preserves_value _ _ hb
  refine .andI (nonnegative_of_representation _ _ _ hb rep)
    (power_ceiling hd ?_ (product hd hx hy) ?_)
  · ipra_rw [embed_multiply] using [subst_bounded]
    refine bounded_product _ _ _ _ _ _ pos.andE₂ hb (cover x) ?_
    have h := exact_bound hb rep
    ipra_rw [← zabs_ofNat (top D a)] using [subst_bounded]
    exact h
  · dsimp only [a,remaining,A,B]
    ipra_zle zsl (zfloor_bounds c r hr).andE₁

#print axioms allowance_spec

end LeanProofs.IPRA.Analysis.RationalLogarithmRate
