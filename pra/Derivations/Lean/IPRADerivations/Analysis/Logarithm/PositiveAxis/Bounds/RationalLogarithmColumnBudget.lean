import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.RationalLogarithmCappedPower
import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.RationalLogarithmEnclosures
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
open LeanProofs.IPRA.Foundations.SignedFloor (zfloor zfloor_bounds le_zfloor)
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

def multiplier (x D : PTm n) :=
  let A := RationalPositiveCover.top x
  let B := RationalPositiveCover.bottom x
  Enclosure.atPrecision A B D (exponentBound A B)

def remaining (x D r : PTm n) (c : ZT n) :=
  zfloor c r - (multiplier x D).price - ZT.ofNat one

theorem multiplier_valid (x : PTm n) (hd : Γ ⊢[PRAAx] le one D) :
    Γ ⊢[PRAAx] (multiplier x D).valid D :=
  Enclosure.of_ratio hd (RationalPositiveCover.positive x).andE₁
    (RationalPositiveCover.positive x).andE₂ (le_refl _)

/-- Two ticks for enclosing the fixed multiplier and one for the
exponential ceiling suffice to pay any certified logarithmic bound. -/
theorem remaining_of_rate {x : PTm n} {a b c : ZT n}
    (hd : Γ ⊢[PRAAx] le one D) (hr : Γ ⊢[PRAAx] le one r)
    (h : Γ ⊢[PRAAx] under (RationalPositiveCover.top x) (RationalPositiveCover.bottom x) D a)
    (cost : Γ ⊢[PRAAx] zle (ZT.ofNat r * (a + b + ZT.ofNat (succ two))) c) :
    Γ ⊢[PRAAx] zle b (remaining x D r c) := by
  have e : Γ ⊢[PRAAx] zle (multiplier x D).price (a + ZT.ofNat two) :=
    Enclosure.price_bound hd (multiplier_valid x hd) h
  have f := le_zfloor _ _ _ hr cost
  unfold remaining
  ipra_zle zsl f + zsl e

def allowance (x D r : PTm n) (c : ZT n) :=
  let a := remaining x D r c
  normalize (ZT.ofNat (top D a)) (bottom D a)

theorem allowance_spec (x : PTm n) (c : ZT n) (hd : Γ ⊢[PRAAx] le one D)
    (hr : Γ ⊢[PRAAx] le one r) :
    let R := allowance x D r c
    Γ ⊢[PRAAx] sign R ⋏ rationalLE (RationalScalarPowerGaussianEmbedding.power (multiply x R) r)
      (normalize (ZT.ofNat (top D c)) (bottom D c)) := by
  intro R
  let a := remaining x D r c
  have pos := RationalPositiveCover.positive (Γ := Γ) x
  have hx := (multiplier_valid x hd).andE₁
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
  · dsimp only [a,remaining]
    ipra_zle zsl (zfloor_bounds c r hr).andE₁

#print axioms multiplier_valid
#print axioms remaining_of_rate
#print axioms allowance_spec

end LeanProofs.IPRA.Analysis.RationalLogarithmRate
