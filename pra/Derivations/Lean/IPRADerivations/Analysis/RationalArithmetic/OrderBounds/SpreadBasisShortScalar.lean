import IPRADerivations.Analysis.RationalArithmetic.Embeddings.RationalGaussianEmbedding

/-! Recover a rational upper bound from a Gaussian estimate on an embedded scalar. -/

set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadColumnBasis.Short

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GapDecision (zabs zabs_sq)
open ComplexLogarithmRemainder (normSq normSq_code)
open GaussianRationalMetric (bounded bounded_to_cleared)
open GaussianRationalSyntheticBounds (natCode natCode_represents)
open RationalArgmin (rationalLE)
open RationalSupMetric (numeratorOf denominatorOf)
open RationalGaussianEmbedding (embed native embed_represents)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem scalar_upper (a A : PTm n) (h : Γ ⊢[PRAAx] bounded (embed a) A one) :
    Γ ⊢[PRAAx] rationalLE a (natCode A) := by
  let D := denominatorOf a
  let z := numeratorOf a
  have hd := RationalArgmin.denominator_positive (Γ := Γ) a
  have u := bounded_to_cleared (embed a) (native z) D A one hd (le_refl _) (embed_represents a) h
  have e : Γ ⊢[PRAAx] normSq (native z) ≐ zabs z * zabs z := by
    apply deriveNat
    rw [native, normSq_code, zabs_sq]
    simp [ZT.toZ_ofNat, pow_two]
  have hz : Γ ⊢[PRAAx] le (zabs z) (A*D) :=
    Common.le_of_sq_le (le_congr ((congrMul (.eqRefl (one*one)) e).eqTrans (by ipra_ring)) (by ipra_ring) u)
  apply RationalArithmetic.order_of_representations a (natCode A) z (ZT.ofNat A) D one
    (RationalRepresentations.represents_self a) (natCode_represents A) hd (le_refl _)
  change Γ ⊢[PRAAx] le ((z.pos*one+z.neg*zero)+(A*zero+zero*D))
    ((A*D+zero*zero)+(z.pos*zero+z.neg*one))
  have hp : Γ ⊢[PRAAx] le z.pos (z.neg + zabs z) := LeanProofs.IPRA.Probability.MedianWeighted.le_add_ad z.pos z.neg
  exact le_congr (by ipra_ring) (by ipra_ring) (le_trans hp (add_le_add_left z.neg hz))

#print axioms scalar_upper

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadColumnBasis.Short
