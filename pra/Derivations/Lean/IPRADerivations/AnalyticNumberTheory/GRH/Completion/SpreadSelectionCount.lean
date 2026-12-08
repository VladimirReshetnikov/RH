import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSelectionDecay
import IPRADerivations.Core.Division

/-!
# The constants of the greedy selection and the number of translates

`SpreadSelectionDecay` proves the geometric decay for arbitrary constants. This module fixes the
constants of the source proof (`New.IsSpread.exists_codim_le`,
`New.IsSpread.exists_few_le_finrank_iSup_range`, `New.Data.enough_forms`) and counts the steps.
`dim` is the target dimension, `dimR` the dimension of the ramified source, and `E` the numerator
of the rank fraction `E / (E + 1)` (in the source proof `E = 2 x₁² b`, so `E + 1` is the constant
`K` of `enough_forms` and `16 ε = 1 / (E + 1)`).

* `spreadDecay ρ K E dim dimR x`: for every `k < K`, if `(E + 1) · ρ(k) < E · dim`, then
  `5 · dim · ρ(k) + 2 · dimR · dim ≤ 5 · dim · ρ(k+1) + 2 · dimR · ρ(k)`. This is the conclusion of
  `IsSpread.exists_codim_le` with the denominators cleared: the codimension is multiplied by at most
  `1 - 2 dimR / (5 dim)`.
* `decayEnough E dim dimR K`: `(E + 1) · (5 dim ∸ 2 dimR) ^ K ≤ (5 dim) ^ K`, that is
  `(1 - 2 dimR / (5 dim)) ^ K ≤ 1 / (E + 1)`.
* `rank_fraction`: from `1 ≤ dim`, `rankSequence`, `spreadDecay` and `decayEnough`,
  `E · dim ≤ (E + 1) · ρ(K)`.
* `enough_mono`, `decay_enough_mono`: `decayEnough` passes from `K` to every `K' ≥ K`.
* `stepCount dim dimR logB logDen`: the quotient of `3 · dim · logB` by `dimR · logDen`, the largest
  number of translates allowed by the count `t · dimR · logDen ≤ 3 · dim · logB` (`step_count_le`,
  `le_step_count`).
* `decay_enough_at_step_count`: if `decayEnough` holds at some `t` that satisfies the count, it
  holds at `stepCount`.

Not proved here: `decayEnough` at `stepCount`. In the source proof it follows from
`log (E + 1) ≤ (6/5) · log b - 1` (a clause of `HasLogBound`) by `1 - y ≤ exp (-y)`: the number of
steps `l = ⌈log (E + 1) · 5 dim / (2 dimR)⌉` satisfies both `(1 - 2 dimR / (5 dim)) ^ l ≤ 1 / (E + 1)`
and `l · dimR ≤ (5/2) (1 + log (E + 1)) · dim ≤ 3 · log b · dim`. Here `logB / logDen` stands for
`log b`. The comparison of a power with an exponential is not available as arithmetic on terms, so
the power inequality itself is the hypothesis.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSelectionCount

open_ipra
open SpreadSelectionDecay (rankSequence spreadGain rank_fraction_of_spread)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ### The constants of the source proof -/

/-- **The spread inequality on the rank sequence.** `ρ(k)` is the dimension of the span of the
images of the ramified source under the first `k` selected translates (the maps
`New.Data.projectedPoincare s`), `dim` is the target dimension and `dimR` the dimension of the
ramified source. The formula says: for every `k < K`, if the span still misses more than the share
`1 / (E + 1)` of the target, `(E + 1) · ρ(k) < E · dim`, then the next selected translate adds at
least the share `2 dimR / (5 dim)` of the missing dimension,
`5 · dim · ρ(k) + 2 · dimR · dim ≤ 5 · dim · ρ(k+1) + 2 · dimR · ρ(k)`.

In the source proof this is `New.IsSpread.exists_codim_le` for the spread family
`New.Data.isSpread_goodPoincare` restricted to the ramified source (`New.IsSpread.domRestrict`),
with `ε = 1 / (16 (E + 1))`, and `finrank_sup_range_add_finrank_comap` to read the dimension of a
preimage as a difference of ranks. -/
def spreadDecay (ρ : PTm 2) (K E dim dimR x : PTm n) : Fm PTm n :=
  spreadGain ρ (num 5 * dim) (two * dimR) E (E + one) dim K x

/-- `K` steps suffice: `(E + 1) · (5 dim ∸ 2 dimR) ^ K ≤ (5 dim) ^ K`. -/
def decayEnough (E dim dimR K : PTm n) : Fm PTm n :=
  le ((E + one) * pw (monus (num 5 * dim) (two * dimR)) K) (pw (num 5 * dim) K)

/-- **The rank fraction with the constants of the source proof.** -/
theorem rank_fraction (ρ : PTm 2) (K E dim dimR x : PTm n)
    (hdim : Γ ⊢[PRAAx] le one dim)
    (seq : Γ ⊢[PRAAx] rankSequence ρ K dim x)
    (spread : Γ ⊢[PRAAx] spreadDecay ρ K E dim dimR x)
    (enough : Γ ⊢[PRAAx] decayEnough E dim dimR K) :
    Γ ⊢[PRAAx] le (E * dim) ((E + one) * inst2 ρ K x) := by
  have hb : Γ ⊢[PRAAx] le one (num 5 * dim) := by ipra_le 4 * 𝔞 dim + sl hdim
  exact rank_fraction_of_spread ρ (monus (num 5 * dim) (two * dimR)) (num 5 * dim) (two * dimR)
    E (E + one) dim K x hb (Common.le_add_monus (num 5 * dim) (two * dimR)) (le_refl (E + one))
    seq spread enough

/-! ### More steps keep the decay -/

/-- If `a ≤ b` and `E1 · a ^ K ≤ b ^ K`, then `E1 · a ^ K' ≤ b ^ K'` for `K ≤ K'`. -/
theorem enough_mono (a b E1 K K' : PTm n)
    (hab : Γ ⊢[PRAAx] le a b) (hK : Γ ⊢[PRAAx] le K K')
    (h : Γ ⊢[PRAAx] le (E1 * pw a K) (pw b K)) :
    Γ ⊢[PRAAx] le (E1 * pw a K') (pw b K') := by
  have ea : Γ ⊢[PRAAx] pw a K' ≐ pw a K * pw a (monus K' K) :=
    (congrAp2 powF (eq_add_of_le hK) (.eqRefl a)).eqTrans (pw_add a K (monus K' K))
  have eb : Γ ⊢[PRAAx] pw b K' ≐ pw b K * pw b (monus K' K) :=
    (congrAp2 powF (eq_add_of_le hK) (.eqRefl b)).eqTrans (pw_add b K (monus K' K))
  have more : Γ ⊢[PRAAx] le (pw a (monus K' K)) (pw b (monus K' K)) := pw_le_pw (monus K' K) hab
  have main : Γ ⊢[PRAAx] le (E1 * (pw a K * pw a (monus K' K))) (pw b K * pw b (monus K' K)) := by
    ipra_le sl h * 𝔞 (pw a (monus K' K)) + 𝔞 (pw b K) * sl more
  exact le_congr (congrMul (.eqRefl E1) ea.eqSymm) eb.eqSymm main

theorem decay_enough_mono (E dim dimR K K' : PTm n)
    (hK : Γ ⊢[PRAAx] le K K')
    (h : Γ ⊢[PRAAx] decayEnough E dim dimR K) :
    Γ ⊢[PRAAx] decayEnough E dim dimR K' :=
  enough_mono (monus (num 5 * dim) (two * dimR)) (num 5 * dim) (E + one) K K'
    (Common.monus_le_self (num 5 * dim) (two * dimR)) hK h

/-! ### The number of translates -/

/-- The largest number of translates allowed by the count: `⌊3 · dim · logB / (dimR · logDen)⌋`. -/
def stepCount (dim dimR logB logDen : PTm n) : PTm n :=
  quo (num 3 * dim * logB) (dimR * logDen)

/-- The translate count, in the form of the hypothesis `count` of
`EffectiveIndexPayment.index_charge_pay`. -/
theorem step_count_le (dim dimR logB logDen : PTm n)
    (hR : Γ ⊢[PRAAx] le one dimR) (hD : Γ ⊢[PRAAx] le one logDen) :
    Γ ⊢[PRAAx] le (stepCount dim dimR logB logDen * dimR * logDen) (num 3 * dim * logB) := by
  have h := Division.quo_mul_le (x := num 3 * dim * logB)
    (Common.pos_of_one_le (Common.one_le_mul dimR logDen hR hD))
  unfold stepCount
  exact le_congr (by ipra_ring) (.eqRefl _) h

/-- Every number of translates that satisfies the count is at most `stepCount`. -/
theorem le_step_count (dim dimR logB logDen t : PTm n)
    (hR : Γ ⊢[PRAAx] le one dimR) (hD : Γ ⊢[PRAAx] le one logDen)
    (count : Γ ⊢[PRAAx] le (t * dimR * logDen) (num 3 * dim * logB)) :
    Γ ⊢[PRAAx] le t (stepCount dim dimR logB logDen) := by
  have cleared : Γ ⊢[PRAAx] le ((dimR * logDen) * t) (num 3 * dim * logB) :=
    le_congr (by ipra_ring) (.eqRefl _) count
  unfold stepCount
  exact Division.le_quo_of_mul_le
    (Common.pos_of_one_le (Common.one_le_mul dimR logDen hR hD)) cleared

/-- If some number of translates satisfies the count and suffices for the decay, then `stepCount`
suffices for the decay. -/
theorem decay_enough_at_step_count (E dim dimR logB logDen t : PTm n)
    (hR : Γ ⊢[PRAAx] le one dimR) (hD : Γ ⊢[PRAAx] le one logDen)
    (count : Γ ⊢[PRAAx] le (t * dimR * logDen) (num 3 * dim * logB))
    (enough : Γ ⊢[PRAAx] decayEnough E dim dimR t) :
    Γ ⊢[PRAAx] decayEnough E dim dimR (stepCount dim dimR logB logDen) :=
  decay_enough_mono E dim dimR t (stepCount dim dimR logB logDen)
    (le_step_count dim dimR logB logDen t hR hD count) enough

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSelectionCount
