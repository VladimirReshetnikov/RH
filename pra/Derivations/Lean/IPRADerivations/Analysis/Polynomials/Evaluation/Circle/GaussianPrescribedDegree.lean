import IPRADerivations.Analysis.Polynomials.Evaluation.Circle.GaussianCircleTruncation
import IPRADerivations.Analysis.Polynomials.Products.Convolution.GaussianPolynomialPrefixZero
import IPRADerivations.Analysis.Polynomials.Representation.GaussianRationalPolynomialBuffers

/-! # A prescribed degree for polynomial approximations

The input can be empty or shorter than the requested output. We
pad before truncating so that every output has exactly d+1 slots.
The constant term is unchanged. -/

set_option autoImplicit false
set_option maxHeartbeats 1650000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.Analysis.GaussianCircleTruncation

open_ipra

open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderCauchyScaledCircle
  (evaluatedCircle subst_evaluatedCircle normalized_coefficient_bounds)
open GaussianDominantPairAlgebra (radiusPoint radius_bounded)
open GaussianPolynomialLowPrefix (polynomial polynomial_length truncated_zero original_evaluation
  subst_polynomial)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalHorner (evaluate qzero qmul)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalPolynomialBuffers (leftPad pad_evaluation pad_length subst_leftPad)
open GaussianRationalReciprocal (bounded_product_one_right bound_congr)
open GaussianRationalValueEquality (evaluation_query_proper)

variable {n : ℕ} {Γ : List (Fm PTm n)} {C t A d z p : PTm n}

def shorten (C d : PTm n) := polynomial (leftPad C (succ d)) (d+length C) d

ipra_subst shorten [subst_polynomial,subst_leftPad,PTm.subst_succ,PTm.subst_add,subst_length]

private theorem padded_length (C d : PTm n) :
    Γ ⊢[PRAAx] length (leftPad C (succ d)) ≐ succ (d+length C) :=
  (pad_length C (succ d)).eqTrans (by ipra_ring)

theorem shorten_length (C d : PTm n) : Γ ⊢[PRAAx] length (shorten C d) ≐ succ d :=
  polynomial_length _ _ _

theorem shorten_center (C d : PTm n) :
    Γ ⊢[PRAAx] evaluate (shorten C d) qzero ≐ evaluate C qzero :=
  (truncated_zero _ _ _ (padded_length C d)).eqTrans (pad_evaluation _ _ _)

theorem padded_circle (d : PTm n) (cap : Γ ⊢[PRAAx] evaluatedCircle C t A one) :
    Γ ⊢[PRAAx] evaluatedCircle (leftPad C d) t A one := by
  unfold evaluatedCircle
  ipra_enter [hi] using [subst_leftPad]
  have h := cap.allOpen.wk.impE hi
  simp only [Syn.shift,InductTactics.subst_one] at h
  exact bound_congr (pad_evaluation _ _ _).eqSymm (.eqRefl _) (.eqRefl _) h

theorem shorten_tail (d : PTm n) (hp : Γ ⊢[PRAAx] le one p)
    (cap : Γ ⊢[PRAAx] evaluatedCircle C (radiusPoint (succ p) p) A one)
    (hz : Γ ⊢[PRAAx] bounded z one one) :
    Γ ⊢[PRAAx] distanceBounded (evaluate C z) (evaluate (shorten C d) z)
      (A*succ p*pw p (succ d)) (pw (succ p) (succ d)) := by
  let D := d+length C
  let P := leftPad C (succ d)
  let t := radiusPoint (succ p) p
  let w := qmul (radiusPoint p (succ p)) z
  have pos := Common.one_le_succ (Γ := Γ) p
  have hw : Γ ⊢[PRAAx] bounded w p (succ p) :=
    bound_congr (.eqRefl _) (Common.mul_one_right p) (.eqRefl _)
      (bounded_product_one_right pos (radius_bounded _ _ pos) hz)
  have hd : Γ ⊢[PRAAx] le d D := le_add_right _ _
  have hlen := padded_length (Γ := Γ) C d
  have coeff := normalized_coefficient_bounds P D t A hlen (padded_circle (succ d) cap)
  have err := GaussianContractiveHornerTail.finite_tail P D d t w A p hlen hd coeff hw
  have read := radius_rescale (succ p) p z pos hp
  exact distance_congr ((evaluation_query_proper P _ z read).eqTrans (pad_evaluation _ _ _))
    ((original_evaluation P D d (qmul t w) hd).eqSymm.eqTrans
      (evaluation_query_proper (shorten C d) _ z read)) (.eqRefl _) (.eqRefl _) err

#print axioms shorten_length
#print axioms shorten_center
#print axioms padded_circle
#print axioms shorten_tail

end LeanProofs.IPRA.Analysis.GaussianCircleTruncation
