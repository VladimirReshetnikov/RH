import IPRADerivations.AnalyticNumberTheory.GRH.Completion.EffectiveIndexBound
import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Comparison.TerminalLongFormBudget

/-!
# The index charge of the effective index product in the terminal lower volume

`TerminalLongFormBudget.lower_volume_of_height_and_index` takes the index loss as one term `idx`
at the common denominator of the terminal comparison, with the inequality
`idx ≤ 3 · v · loss` (its hypothesis `indexPay`) and with the summand `2 · idx` in
`TerminalLongFormBudget.heightBudget`. The loss of
`PrimeRemainderPairedNearBound.terminalComparisons` has the form `(A · logB ^ 4) · Z`, where
`logB / logDen` is the logarithm of the weight base.

This module fixes the index charge of `t` translates as `t · dimR` copies of the error unit
`(A · logB ^ 3 · logDen) · Z` (`indexCharge`) and derives, for arbitrary terms in an arbitrary
context:

* `index_charge_pay`: the cleared translate count `t · dimR · logDen ≤ 3 · v · logB` gives
  `indexCharge ≤ 3 · v · ((A · logB ^ 4) · Z)`, which is `indexPay` at the terminal loss;
* `lower_volume_of_index_charge`: the lower volume row of the terminal comparison from the height
  budget at this index charge;
* `effective_product_pow_le_charge`: if the bit budget `f · R` of the effective index product per
  ramified source dimension, at a denominator `Dc`, is at most `Zn` error units, then
  `(effectiveProduct ^ t) ^ Dc ≤ 2 ^ (Zn · indexCharge)`.

Each statement is conditional on exactly the hypotheses in its signature. The module does not
prove the height budget at this index charge, and it does not identify `Dc`, `Zn` and the source
parameters with the terms of the terminal comparison.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.EffectiveIndexPayment

open_ipra exports
open TerminalSignedComparison (lowerVolume)
open TerminalLongFormBudget (rankFactor heightBudget lower_volume_of_height_and_index)
open SourceIndexEffectiveProduct (effectiveProduct)
open EffectiveIndexBound (scaleCost effective_product_pow_le_budget)

variable {k : ℕ} {Γ : List (Fm PTm k)}

/-- The error unit at the scale of a loss `(A · logB ^ 4) · Z`: one factor `logB / logDen` less. -/
def errorUnit (A logB logDen Z : PTm k) : PTm k := (A * pw logB (num 3) * logDen) * Z

/-- The index charge of `t` translates of a family of ramified source dimension `dimR`. -/
def indexCharge (t dimR A logB logDen Z : PTm k) : PTm k := t * dimR * errorUnit A logB logDen Z

/-- The cleared translate count pays the index charge with three losses per target dimension. -/
theorem index_charge_pay (t dimR v A logB logDen Z : PTm k)
    (count : Γ ⊢[PRAAx] le (t * dimR * logDen) (num 3 * v * logB)) :
    Γ ⊢[PRAAx] le (indexCharge t dimR A logB logDen Z) (num 3 * v * ((A * pw logB (num 4)) * Z)) := by
  have fourth : Γ ⊢[PRAAx] pw logB (num 4) ≐ pw logB (num 3) * logB := pw_succ logB (num 3)
  have scaled := mul_le_mul_right (A * pw logB (num 3) * Z) count
  unfold indexCharge errorUnit
  refine le_congr (by ipra_ring) ?_ scaled
  ipra_lc 𝔞 (num 3 * v * A * Z) * natEq fourth.eqSymm

/-- The height budget at the index charge gives the lower volume row of the terminal comparison,
once the translate count, the rank fraction and the level allowance are supplied. -/
theorem lower_volume_of_index_charge
    (N level levelNumerator r v H vp vm gp gm err t dimR A logB logDen Z : PTm k)
    (hrv : Γ ⊢[PRAAx] le r v)
    (rank : Γ ⊢[PRAAx] le (rankFactor N level * v) ((rankFactor N level + one) * r))
    (levelPay : Γ ⊢[PRAAx] le levelNumerator ((A * pw logB (num 4)) * Z))
    (count : Γ ⊢[PRAAx] le (t * dimR * logDen) (num 3 * v * logB))
    (height : Γ ⊢[PRAAx] heightBudget N level levelNumerator r v H ((A * pw logB (num 4)) * Z)
      vp vm gp gm (indexCharge t dimR A logB logDen Z) err) :
    Γ ⊢[PRAAx] lowerVolume r v H ((A * pw logB (num 4)) * Z) vp vm gp gm err :=
  lower_volume_of_height_and_index N level levelNumerator r v H _ vp vm gp gm _ err hrv rank levelPay
    (index_charge_pay t dimR v A logB logDen Z count) height

/-- If the bit budget of the effective index product per ramified source dimension, at the
denominator `Dc`, is at most `Zn` error units, then the product for `t` translates, raised to
`Dc`, is at most two to `Zn` index charges. -/
theorem effective_product_pow_le_charge
    (N X d q m f a b dim dimR R t A logB logDen Z Dc Zn : PTm k)
    (scale : Γ ⊢[PRAAx] le (two * scaleCost N X m a b) R)
    (hdim : Γ ⊢[PRAAx] le dim (two * dimR))
    (unit : Γ ⊢[PRAAx] le (f * R * Dc) (Zn * errorUnit A logB logDen Z)) :
    Γ ⊢[PRAAx] le (pw (pw (effectiveProduct N X d q m f a b dim) t) Dc)
      (pw two (Zn * indexCharge t dimR A logB logDen Z)) := by
  have bits := effective_product_pow_le_budget N X d q m f a b dim dimR R t scale hdim
  have paid : Γ ⊢[PRAAx] le (t * (dimR * (f * R)) * Dc) (Zn * indexCharge t dimR A logB logDen Z) := by
    unfold indexCharge
    exact le_congr (by ipra_ring) (by ipra_ring) (mul_le_mul_left (t * dimR) unit)
  exact le_trans (le_congr (.eqRefl _) (pw_pow two _ Dc) (pw_le_pw Dc bits))
    (pw_le_pw_exp Common.one_le_two paid)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.EffectiveIndexPayment
