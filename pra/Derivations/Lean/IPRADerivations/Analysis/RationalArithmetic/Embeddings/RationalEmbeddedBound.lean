import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.RationalEmbeddedRadius

/-! # A bound for an embedded rational, in natural numbers

A rational code `q` whose embedding is bounded by the natural fraction
`U/V` satisfies `V·|num q| ≤ U·den q`. It then passes every product
test that the fraction passes: from `U·bot ≤ top·V` it follows that
`|num q|·bot ≤ top·den q`. No square root and no logarithm is taken. -/

set_option autoImplicit false
set_option maxHeartbeats 400000

namespace LeanProofs.IPRA.Analysis.RationalEmbeddedBound

open_ipra
open LeanProofs.IPRA.Foundations.GapDecision (zabs)
open GaussianRationalMetric (bounded)
open RationalGaussianEmbedding (embed bounded_embed_iff)
open RationalSupMetric (numeratorOf denominatorOf)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Clear a bound for an embedded rational: the squares of the metric
are removed, and the numerator and denominator of the code remain. -/
theorem cleared_bound (q U V : PTm n) (hv : Γ ⊢[PRAAx] le one V)
    (h : Γ ⊢[PRAAx] bounded (embed q) U V) :
    Γ ⊢[PRAAx] le (V*zabs (numeratorOf q)) (U*denominatorOf q) :=
  le_congr (mul_comm _ _) (.eqRefl _) ((bounded_embed_iff q U hv).iffMp h)

/-- A rational bounded by `U/V` passes every product test that `U/V`
passes. -/
theorem cross_bound (q U V bot top : PTm n) (hV : Γ ⊢[PRAAx] le one V)
    (cap : Γ ⊢[PRAAx] bounded (embed q) U V)
    (cross : Γ ⊢[PRAAx] le (U*bot) (top*V)) :
    Γ ⊢[PRAAx] le (zabs (numeratorOf q)*bot) (top*denominatorOf q) := by
  have e := cleared_bound q U V hV cap
  apply Common.mul_cancel_le hV
  ipra_le 𝔞 bot * sl e + 𝔞 (denominatorOf q) * sl cross

#print axioms cleared_bound
#print axioms cross_bound

end LeanProofs.IPRA.Analysis.RationalEmbeddedBound
