import IPRADerivations.Analysis.Polynomials.Evaluation.GaussianPolynomialAxialMean
import IPRADerivations.Analysis.Polynomials.Horner.GaussianRationalHornerPrefixTaylor
import IPRADerivations.Analysis.Polynomials.RootFinding.BalancedRadius.GaussianTranslatedBalancedRadius
import IPRADerivations.Analysis.RationalArithmetic.Complex.GaussianRationalInverseQuadraticAlgebra

/-! The sum of the four actual neighboring polynomial values differs
from four times the center by a fourth-order error. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianPolynomialAxialDefect

open_ipra
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianArctangentCayleyValues (imaginaryPoint imaginaryCode)
open GaussianBalancedRadiusSyntax (coefficient)
open GaussianCoefficientL1 (coefficientNorm)
open GaussianEuclideanDistanceName (fraction)
open GaussianPolynomialAxialMean (axialSum cubic rotate axial_defect)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalHorner (evaluate hornerF qadd qmul qzero)
open GaussianRationalHornerPrefixTaylor (original_prefix_tail)
open GaussianRationalMetric (bounded distanceBounded qnegative)
open GaussianRationalNaturalScale (natScale natScale_congr)
open GaussianRationalPowerExpansion (partialSum prefix_zero prefix_succ)
open GaussianRationalReciprocal (bound_congr bounded_negative bounded_product power power_zero power_succ)
open GaussianRationalSyntheticDivision (qadd_congr qmul_congr)
open GaussianRationalTranslation (translated translated_length translation_evaluation)
open GaussianTranslatedBalancedRadius (constant_coefficient)
open RationalArgmin (rationalLE)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem cubic_power_sum (a b c d w : PTm n) :
    Γ ⊢[PRAAx] qadd (qadd (qadd (qadd qzero (qmul a (power w zero)))
      (qmul b (power w one))) (qmul c (power w two))) (qmul d (power w (num 3))) ≐ cubic a b c d w := by
  have e₀ := power_zero (Γ := Γ) w
  have e₁ := (power_succ w zero).eqTrans (qmul_congr e₀ (.eqRefl w))
  have e₂ := GaussianRationalInverseQuadraticAlgebra.power_two_raw (Γ := Γ) w
  have e₃ := (power_succ w two).eqTrans (qmul_congr e₂ (.eqRefl w))
  refine (qadd_congr (qadd_congr (qadd_congr
    (qadd_congr (.eqRefl qzero) (qmul_congr (.eqRefl a) e₀)) (qmul_congr (.eqRefl b) e₁))
    (qmul_congr (.eqRefl c) e₂)) (qmul_congr (.eqRefl d) e₃)).eqTrans ?_
  ipra_gauss_eq using [cubic]

private theorem prefix_cubic (P N w : PTm n) (hN : Γ ⊢[PRAAx] le (num 3) N) :
    Γ ⊢[PRAAx] partialSum P N w (num 4) ≐ cubic (coefficient P N zero) (coefficient P N one)
      (coefficient P N two) (coefficient P N (num 3)) w := by
  have h₂ : Γ ⊢[PRAAx] le two N := le_trans (le_succ_self two) hN
  have h₁ : Γ ⊢[PRAAx] le one N := le_trans Common.one_le_two h₂
  have e₀ := prefix_zero (Γ := Γ) P N w
  have e₁ := prefix_succ P N w zero (zero_le (Γ := Γ) N)
  have e₂ := prefix_succ P N w one h₁
  have e₃ := prefix_succ P N w two h₂
  have e₄ := prefix_succ P N w (num 3) hN
  have first := e₁.eqTrans (qadd_congr e₀ (.eqRefl _))
  have second := e₂.eqTrans (qadd_congr first (.eqRefl _))
  have third := e₃.eqTrans (qadd_congr second (.eqRefl _))
  have fourth := e₄.eqTrans (qadd_congr third (.eqRefl _))
  exact fourth.eqTrans (cubic_power_sum _ _ _ _ _)

private theorem rotate_bounded (w a b : PTm n) (hb : Γ ⊢[PRAAx] le one b)
    (hw : Γ ⊢[PRAAx] bounded w a b) : Γ ⊢[PRAAx] bounded (rotate w) a b := by
  have unit : Γ ⊢[PRAAx] bounded (imaginaryPoint : PTm n) one one := by
    ipra_gauss_bound using [imaginaryPoint, imaginaryCode]
  exact bound_congr (.eqRefl _) (one_mul a) (one_mul b)
    (bounded_product _ _ _ _ _ _ (le_refl one) hb unit hw)

private theorem translated_sample (C N z v A B a b : PTm n)
    (hlen : Γ ⊢[PRAAx] length C ≐ succ N) (hN : Γ ⊢[PRAAx] le (num 3) N)
    (hB : Γ ⊢[PRAAx] le one B) (hb : Γ ⊢[PRAAx] le one b) (hab : Γ ⊢[PRAAx] le a b)
    (hNorm : Γ ⊢[PRAAx] rationalLE (coefficientNorm (translated C N z)) (fraction A B))
    (hv : Γ ⊢[PRAAx] bounded v a b) :
    let P := translated C N z
    Γ ⊢[PRAAx] distanceBounded (evaluate C (GaussianRationalHorner.qadd z v))
      (cubic (coefficient P N zero) (coefficient P N one) (coefficient P N two) (coefficient P N (num 3)) v)
      (A*pw a (num 4)) (B*pw b (num 4)) := by
  intro P
  have len := translated_length (Γ := Γ) C N z
  have count : Γ ⊢[PRAAx] le (succ N) (length P) :=
    le_congr (.eqRefl _) len.eqSymm (le_refl _)
  have actual := (congrAp3 hornerF len.eqSymm (.eqRefl P) (.eqRefl v)).eqTrans
    (translation_evaluation C N z v hlen)
  exact distance_congr actual (prefix_cubic P N v hN) (.eqRefl _) (.eqRefl _)
    (original_prefix_tail P N (num 3) v A B a b count hN hB hb hab hNorm hv)

/-- The four original neighbors of z have axial defect at most
(4 (A/B)(a/b)^4), using the norm bound on the translated coefficients. -/
theorem evaluated_axial_defect (C N z w A B a b : PTm n)
    (hlen : Γ ⊢[PRAAx] length C ≐ succ N) (hN : Γ ⊢[PRAAx] le (num 3) N)
    (hB : Γ ⊢[PRAAx] le one B) (hb : Γ ⊢[PRAAx] le one b) (hab : Γ ⊢[PRAAx] le a b)
    (hNorm : Γ ⊢[PRAAx] rationalLE (coefficientNorm (translated C N z)) (fraction A B))
    (hw : Γ ⊢[PRAAx] bounded w a b) :
    let f (v : PTm n) := evaluate C (GaussianRationalHorner.qadd z v)
    Γ ⊢[PRAAx] distanceBounded (axialSum (f w) (f (qnegative w)) (f (rotate w)) (f (qnegative (rotate w))))
      (natScale (num 4) (evaluate C z)) (num 4*A*pw a (num 4)) (B*pw b (num 4)) := by
  intro f
  have hV := rotate_bounded w a b hb hw
  have pay (v : PTm n) (hv : Γ ⊢[PRAAx] bounded v a b) :=
    translated_sample C N z v A B a b hlen hN hB hb hab hNorm hv
  have together := axial_defect _ _ _ _ w _ _ _ _ _ _ (Common.one_le_mul _ _ hB (pw_one_le hb _))
    (pay w hw) (pay (qnegative w) (bounded_negative _ _ _ hb hw))
    (pay (rotate w) hV) (pay (qnegative (rotate w)) (bounded_negative _ _ _ hb hV))
  exact distance_congr (.eqRefl _) (natScale_congr (.eqRefl _) (constant_coefficient C N z))
    (by ipra_ring) (.eqRefl _) together

#print axioms evaluated_axial_defect

end LeanProofs.IPRA.Analysis.GaussianPolynomialAxialDefect
