import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalGramHadamard

/-! # A natural fraction bounding a rational Gram determinant

The caps of Hadamard's bound are given as natural fractions `a/b` and
`c/e`. The determinant of `Yᵀ H Y` is then bounded by the fraction
with numerator `a^r·c^(m-r)` and denominator `b^r·e^(m-r)`, in the
form used for products of scalar factors. -/

set_option autoImplicit false
set_option maxHeartbeats 450000

namespace LeanProofs.IPRA.Analysis.RationalGramBound

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open ComplexLogarithmRemainder (normSq normSq_code)
open GaussianPositiveRealArithmetic (sign numerator natural_representation)
open GaussianRationalFiniteProduct (qprod)
open GaussianRationalHorner (scalar_congr)
open GaussianRationalL1 (nonnegative_of_representation nonnegative_of_lower)
open GaussianRationalMetric (bounded bounded_of_cleared comparison_to_cleared)
open GaussianRationalSyntheticBounds (natCode)
open RationalArgmin (rationalLE denominator_positive)
open RationalArithmetic (multiply represents)
open RationalDeterminantGramMatrix (gramMatrix)
open RationalGaussianEmbedding (embed embed_from_representation native scalarZero
  scalar_zero_represents)
open RationalGramHadamard (weight gram_hadamard)
open RationalIntegerNormalization (normalize normalize_preserves_value)
open RationalRepresentations (represents_multiply)
open RationalRowSpanGaussianEmbedding (matrix)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalScalarPowerGaussianEmbedding (power)
open RationalSupMetric (denominatorOf)
open TerminalHadamardScalar (rational_power_representation)
open TerminalRowGramMixedHadamard (shortColumns auxiliaryColumns)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The rational scalar `A/B`. -/
def ratio (A B : PTm n) : PTm n := normalize (ZT.ofNat A) B

theorem ratio_represents (A B : PTm n) (hB : Γ ⊢[PRAAx] le one B) :
    Γ ⊢[PRAAx] represents (ratio A B) (ZT.ofNat A) B :=
  normalize_preserves_value _ _ hB

theorem ratio_sign (A B : PTm n) (hB : Γ ⊢[PRAAx] le one B) : Γ ⊢[PRAAx] sign (ratio A B) :=
  nonnegative_of_representation _ A B hB (ratio_represents A B hB)

private theorem cap_represents (L M a b c e r k : PTm n)
    (hL : Γ ⊢[PRAAx] represents L (ZT.ofNat a) b)
    (hM : Γ ⊢[PRAAx] represents M (ZT.ofNat c) e) :
    Γ ⊢[PRAAx] represents (multiply (power L r) (power M k))
      (ZT.ofNat (pw a r*pw c k)) (pw b r*pw e k) := by
  have rep := represents_multiply _ _ _ _ _ _ (rational_power_representation L a b r hL)
    (rational_power_representation M c e k hM)
  refine scalar_congr (.eqRefl _) (ZT.derive ?_) (.eqRefl _) rep
  simp only [ZT.toZ_mul, ZT.toZ_ofNat, Q.mk_mul, map_mul]

private theorem natural_norm (X : PTm n) :
    Γ ⊢[PRAAx] normSq (native (ZT.ofNat X)) ≐ X*X := by
  apply deriveNat
  rw [native, normSq_code]
  simp [ZT.toZ_ofNat, pow_two]

/-- A nonnegative rational below `(a/b)^r·(c/e)^k` is bounded by the
natural fraction with numerator `a^r·c^k` and denominator `b^r·e^k`. -/
theorem fraction_bounded (Q a b c e r k : PTm n)
    (hb : Γ ⊢[PRAAx] le one b) (he : Γ ⊢[PRAAx] le one e)
    (lower : Γ ⊢[PRAAx] rationalLE (natCode zero) Q)
    (upper : Γ ⊢[PRAAx] rationalLE Q (multiply (power (ratio a b) r) (power (ratio c e) k))) :
    Γ ⊢[PRAAx] bounded (embed Q) (pw a r*pw c k) (pw b r*pw e k) := by
  let U := pw a r*pw c k
  let V := pw b r*pw e k
  let X := numerator Q
  let d := denominatorOf Q
  have hz : Γ ⊢[PRAAx] sign (scalarZero : PTm n) :=
    nonnegative_of_representation _ zero one (le_refl one) (scalar_zero_represents one)
  have rq := natural_representation Q (nonnegative_of_lower scalarZero Q hz lower)
  have rc := cap_represents (ratio a b) (ratio c e) a b c e r k
    (ratio_represents a b hb) (ratio_represents c e he)
  have hV : Γ ⊢[PRAAx] le one V := Common.one_le_mul _ _ (pw_one_le hb r) (pw_one_le he k)
  have cmp : Γ ⊢[PRAAx] le (V*X) (U*d) := comparison_to_cleared Q _ X U d V rq rc upper
  refine bounded_of_cleared (embed Q) (native (ZT.ofNat X)) d U V (denominator_positive Q) hV
    (embed_from_representation Q _ _ rq) ?_
  exact le_congr ((by ipra_ring : Γ ⊢[PRAAx] (V*X)*(V*X) ≐ (V*V)*(X*X)).eqTrans
      (congrMul (.eqRefl _) (natural_norm X).eqSymm))
    (by ipra_ring) (Common.mul_le_mul cmp cmp)

/-- The determinant of `Yᵀ H Y` is bounded by the product of the caps
of its weighted squared column norms, written as one natural fraction. -/
theorem gram_bounded (w : PTm 2) (H Y m r x a b c e : PTm n) (hm : Γ ⊢[PRAAx] le one m)
    (hH : Γ ⊢[PRAAx] embed (determinant H m) ≐ qprod (weight w) m x)
    (hr : Γ ⊢[PRAAx] le r m) (hb : Γ ⊢[PRAAx] le one b) (he : Γ ⊢[PRAAx] le one e)
    (short : Γ ⊢[PRAAx] shortColumns w (matrix Y m m) m r x (ratio a b))
    (aux : Γ ⊢[PRAAx] auxiliaryColumns w (matrix Y m m) m m r x (ratio c e)) :
    Γ ⊢[PRAAx] bounded (embed (determinant (gramMatrix H Y m) m))
      (pw a r*pw c (monus m r)) (pw b r*pw e (monus m r)) := by
  have h := gram_hadamard w H Y m r x (ratio a b) (ratio c e) hm hH hr
    (ratio_sign a b hb) (ratio_sign c e he) short aux
  exact fraction_bounded _ a b c e r (monus m r) hb he h.andE₁ h.andE₂

#print axioms fraction_bounded
#print axioms gram_bounded

end LeanProofs.IPRA.Analysis.RationalGramBound
