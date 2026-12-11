import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaStripMellinHead
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaRightGammaPolynomial

/-! A common compact Gamma bound on the strip at either parity. Use
the inverse-square-root bound for the whole head through time one,
then remove the part before the actual lower endpoint. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaRetainedGammaNorm

open_ipra
open LeanProofs.IPRA.Analysis
open ComplexLogarithmRemainder (re)
open GaussianCoefficientNameBounds (bounded_radius_mono)
open GaussianGammaEulerHeadShift (shifted)
open GaussianRationalFiniteSum (sum sum_index_congr sum_canonical)
open GaussianRationalHorner (positive_product)
open GaussianRationalMatrixFiniteSums (sum_split)
open GaussianRationalMetric (bounded)
open GaussianRationalPowerDifference (bounded_sum_one)
open GaussianRationalReciprocal (bound_congr bounded_difference_one)
open GaussianRationalSyntheticDivision (qsub_congr qadd_sub_cancel)
open TwistThetaRightCommonInterval (fineStart)
open TwistThetaRightCommonQuadrature (compactQuadrature)
open TwistThetaRightGammaPolynomial (singleton_suffix_read)
open TwistThetaRightNamedKernel (namedBody namedData)
open TwistThetaStripMellinColumnEnds (column_tail)
open TwistThetaStripMellinHead (column_head)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- This estimate includes the even Gaussian, whose missing linear
factor leaves a possible inverse square root at time zero. -/
theorem compact_gamma_norm (C W E T V j p z r w R B : PTm n)
    (hj : Γ ⊢[PRAAx] le j one)
    (hLow : Γ ⊢[PRAAx] GaussianEulerLowerPowerCoefficients.source (shifted w B) R B two)
    (hHigh : Γ ⊢[PRAAx] GaussianEulerUpperPowerCoefficients.source w R B)
    (hE : Γ ⊢[PRAAx] le one E) (hT : Γ ⊢[PRAAx] le one T) (hV : Γ ⊢[PRAAx] le one V)
    (hS : Γ ⊢[PRAAx] le one (fineStart C W))
    (right : Γ ⊢[PRAAx] zle (re w) (ZT.ofNat B)) (mesh : Γ ⊢[PRAAx] V ≐ E*fineStart C W) :
    Γ ⊢[PRAAx] bounded (compactQuadrature C W E T V j p z r w B) (num 493) one := by
  let S := fineStart C W
  let J := monus (E*T) one*S
  let H := monus (S+J) V
  let x := namedData zero V j p z r w B
  have hET := positive_product E T hE hT
  have endRead : Γ ⊢[PRAAx] S+J ≐ T*V := by
    have start : Γ ⊢[PRAAx] S+J ≐ (one+monus (E*T) one)*S := by unfold J; ipra_ring
    exact start.eqTrans ((congrMul (eq_add_of_le hET).eqSymm (.eqRefl S)).eqTrans
      ((by ipra_ring : Γ ⊢[PRAAx] (E*T)*S ≐ T*(E*S)).eqTrans (congrMul (.eqRefl T) mesh.eqSymm)))
  have upper := le_congr (one_mul V) endRead.eqSymm (mul_le_mul_right V hT)
  have first := column_head S zero V j p z r w R B E one hj hS (le_refl _) mesh.eqSymm
    (le_congr (one_mul one).eqSymm (.eqRefl _) hE) hLow
  have low := column_head V zero V j p z r w R B one one hj hV (le_refl _) (one_mul V) (by ipra_le!) hLow
  have high := column_tail V H zero V j p z r w R B hj hHigh hV right (le_refl V)
  have weight := pw_one_le (Γ := Γ) (le_refl one) (num 3)
  have tail := bounded_radius_mono _ _ _ (num 13) one (positive_product _ _ weight hV) (le_refl one)
    (le_congr (Common.mul_one_right _).eqSymm (.eqRefl _)
      (mul_le_mul_left (num 13) (le_congr (one_mul V) (.eqRefl _) (mul_le_mul_right V weight)))) high
  have split := (sum_index_congr namedBody (eq_add_of_le upper) (.eqRefl x)).eqTrans
    (GaussianRationalMatrixFiniteSums.sum_split namedBody V H x)
  have full := bound_congr split.eqSymm (.eqRefl _) (.eqRefl _) (bounded_sum_one low tail)
  have read := (qsub_congr (GaussianRationalMatrixFiniteSums.sum_split (Γ := Γ) namedBody S J x)
    (.eqRefl _)).eqTrans (qadd_sub_cancel _ _ (sum_canonical _ _ _))
  have native := singleton_suffix_read (Γ := Γ) S J V j p z r w B
  exact bound_congr (read.eqTrans native.eqSymm) (by ipra_ring) (.eqRefl _) (bounded_difference_one full first)

#print axioms compact_gamma_norm

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaRetainedGammaNorm
