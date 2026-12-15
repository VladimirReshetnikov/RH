import IPRADerivations.Analysis.RationalArithmetic.Embeddings.RationalGaussianEmbedding
import IPRADerivations.Analysis.RationalArithmetic.Distances.GaussianRationalMetric
import IPRADerivations.Analysis.Optimization.RationalArgmin

/-! # A bound for an embedded rational, in natural numbers

A rational code `q` whose embedding is bounded by the natural fraction
`U/V` satisfies `V·|num q| ≤ U·den q`. It then passes every product
test that the fraction passes: from `U·bot ≤ top·V` it follows that
`|num q|·bot ≤ top·den q`. No square root and no logarithm is taken. -/

set_option autoImplicit false
set_option maxHeartbeats 400000

namespace LeanProofs.IPRA.Analysis.RationalEmbeddedBound

open_ipra
open LeanProofs.IPRA.Foundations.GapDecision (zabs zabs_sq)
open ComplexLogarithmRemainder (normSq normSq_eval)
open GaussianRationalMetric (bounded bounded_to_cleared)
open RationalGaussianEmbedding (embed embed_represents native)
open RationalSupMetric (numeratorOf denominatorOf)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Clear a bound for an embedded rational: the squares of the metric
are removed, and the numerator and denominator of the code remain. -/
theorem cleared_bound (q U V : PTm n) (hv : Γ ⊢[PRAAx] le one V)
    (h : Γ ⊢[PRAAx] bounded (embed q) U V) :
    Γ ⊢[PRAAx] le (V*zabs (numeratorOf q)) (U*denominatorOf q) := by
  have e : Γ ⊢[PRAAx] normSq (native (numeratorOf q)) ≐
      zabs (numeratorOf q)*zabs (numeratorOf q) := by
    apply deriveNat
    rw [normSq_eval, zabs_sq]
    simp only [native, ComplexLogarithmRemainder.eval_re_code,
      ComplexLogarithmRemainder.eval_im_code, ZT.toZ_ofNat, Q.mk_zero, map_zero]
    ring
  have hs := bounded_to_cleared _ _ _ _ _ (RationalArgmin.denominator_positive q)
    hv (embed_represents q) h
  have lhs : Γ ⊢[PRAAx] (V*V)*normSq (native (numeratorOf q)) ≐
      (V*zabs (numeratorOf q))*(V*zabs (numeratorOf q)) :=
    (congrMul (.eqRefl _) e).eqTrans (by ipra_ring)
  exact Common.le_of_sq_le (le_congr lhs (by ipra_ring) hs)

/-- A rational bounded by `U/V` passes every product test that `U/V`
passes. -/
theorem cross_bound (q U V bot top : PTm n) (hV : Γ ⊢[PRAAx] le one V)
    (cap : Γ ⊢[PRAAx] bounded (embed q) U V)
    (cross : Γ ⊢[PRAAx] le (U*bot) (top*V)) :
    Γ ⊢[PRAAx] le (zabs (numeratorOf q)*bot) (top*denominatorOf q) := by
  have e := cleared_bound q U V hV cap
  have s₁ := Common.mul_le_mul e (le_refl bot)
  have s₂ := Common.mul_le_mul cross (le_refl (denominatorOf q))
  have e₁ : Γ ⊢[PRAAx] V*zabs (numeratorOf q)*bot ≐ V*(zabs (numeratorOf q)*bot) := by
    ipra_ring
  have e₂ : Γ ⊢[PRAAx] U*denominatorOf q*bot ≐ U*bot*denominatorOf q := by ipra_ring
  have e₃ : Γ ⊢[PRAAx] top*V*denominatorOf q ≐ V*(top*denominatorOf q) := by ipra_ring
  exact Common.mul_cancel_le hV (le_trans (le_congr e₁ e₂ s₁) (le_congr (.eqRefl _) e₃ s₂))

#print axioms cleared_bound
#print axioms cross_bound

end LeanProofs.IPRA.Analysis.RationalEmbeddedBound
