import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.RationalEmbeddedRadius
import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.GaussianRationalLowerBounds
import IPRADerivations.Analysis.RationalArithmetic.Representations.RationalAbsoluteProduct

/-! # Upper and lower magnitude tests on embedded rationals -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalGaussianEmbedding

open_ipra
open LeanProofs.IPRA.Foundations.GapDecision (zabs zabs_sq)
open ComplexLogarithmRemainder (normSq normSq_code)
open GaussianRationalLowerBounds (lower lower_from_representation)
open GaussianRationalMetric (bounded comparison_of_cleared)
open RationalAbsoluteProduct (le_abs)
open RationalArgmin (denominator_positive rationalLE transitive)
open RationalIntegerNormalization (normalize normalize_preserves_value)
open RationalSupMetric (denominatorOf numeratorOf)

variable {n : ℕ} {Γ : List (Fm PTm n)} {x A B : PTm n}

theorem embedded_upper (hb : Γ ⊢[PRAAx] le one B) (cap : Γ ⊢[PRAAx] bounded (embed x) A B) :
    Γ ⊢[PRAAx] rationalLE x (normalize (ZT.ofNat A) B) := by
  have d := denominator_positive (Γ := Γ) x
  exact transitive (le_abs x) (comparison_of_cleared _ _ _ _ _ _ d hb
    (normalize_preserves_value _ _ d) (normalize_preserves_value _ _ hb)
    (le_congr (mul_comm _ _) (.eqRefl _) ((bounded_embed_iff _ _ hb).iffMp cap)))

theorem embedded_lower (hb : Γ ⊢[PRAAx] le one B)
    (low : Γ ⊢[PRAAx] le (A*denominatorOf x) (B*zabs (numeratorOf x))) :
    Γ ⊢[PRAAx] lower (embed x) A B := by
  have e : Γ ⊢[PRAAx] normSq (native (numeratorOf x)) ≐
      zabs (numeratorOf x)*zabs (numeratorOf x) := by
    apply deriveNat
    rw [native,normSq_code,zabs_sq]
    simp [ZT.toZ_ofNat,pow_two]
  refine lower_from_representation _ _ _ _ _ (denominator_positive x) hb (embed_represents x) ?_
  exact le_congr (by ipra_ring) ((Prf.eqTrans (by ipra_ring)
    (congrMul (.eqRefl (B*B)) e.eqSymm))) (Common.mul_le_mul low low)


#print axioms embedded_upper
#print axioms embedded_lower

end LeanProofs.IPRA.Analysis.RationalGaussianEmbedding
