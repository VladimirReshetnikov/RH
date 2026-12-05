import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Shared.RetainedWideEvaluatorAgreement

/-! # Agreement of the original raw and Taylor evaluations at the integral report anchor -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedAnchorEvaluatorAgreement

open_ipra
open LeanProofs.IPRA.Analysis
open GeneratedExponentTables (count)
open GaussianRationalHorner (qzero subst_qzero canonical_unique ofGaussian_canonical ofGaussian_represents
  represents_congr zero_represents)
open GaussianRationalMetric (bounded qnegative qnegative_canonical)
open GaussianRationalReciprocal (bound_congr)
open GaussianNameEquivalence (crossEquivalent)
open CharacterRootPhaseCutoffs (productBudget)
open RetainedTaylorWideCutoffTail (wideRadiusNumerator)
open QuarticTaylorCoefficientProgram (anchor subst_anchor)
open QuarticTaylorBudgets (anchor_positive)
open RetainedLocalEvaluatorAgreement (centeredQuery)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem zero_bound (A D : PTm n) (hD : Γ ⊢[PRAAx] le one D) :
    Γ ⊢[PRAAx] bounded (qzero : PTm n) A D := by
  apply GaussianRationalMetric.bounded_of_cleared _ _ one _ _ (le_refl one) hD
    (zero_represents one)
  exact le_congr ((congrMul (.eqRefl _) ComplexLogarithmRemainder.normSq_zero).eqTrans
    (by ipra_ring)).eqSymm (.eqRefl _) (zero_le _)

private theorem ordinate_zero :
    Γ ⊢[PRAAx] RawCharacterWeightedPhaseAgreement.ordinate zero zero one ≐ qzero := by
  have e₀ : Γ ⊢[PRAAx] GaussianRootAlgebra.equal (ComplexPhase.numerator zero zero)
      ComplexLogarithmRemainder.zeroCode := by
    apply GaussianRootAlgebra.equal_of_values
    · unfold ComplexPhase.numerator
      rw [ComplexLogarithmRemainder.eval_re_code, GaussianRootAlgebra.re_zero, ZT.toZ_ofNat]
      ipra_simps
    · unfold ComplexPhase.numerator
      rw [ComplexLogarithmRemainder.eval_im_code, GaussianRootAlgebra.im_zero]
      simp only [ZT.toZ]
      ring
  exact canonical_unique _ _ _ one (ofGaussian_canonical _ _ (le_refl _))
    GaussianRationalSyntheticDivision.qzero_canonical (le_refl _)
    (represents_congr (.eqRefl _) e₀ (.eqRefl _) (ofGaussian_represents _ _ (le_refl _)))
    (zero_represents one)

private theorem weight_at_anchor (J : PTm n) :
    Γ ⊢[PRAAx] RawCharacterNamedRationalPower.weightCoordinate (anchor J) one ≐
      GaussianRationalNaturalScale.naturalPoint (anchor J) := by
  let x := ComplexLogarithmRemainder.scale (anchor J) ComplexLogarithmRemainder.oneCode
  have e : Γ ⊢[PRAAx] GaussianRootAlgebra.equal (GaussianDominantPairAlgebra.radiusNumerator (anchor J)) x := by
    apply GaussianRootAlgebra.equal_of_values <;>
      simp only [x, GaussianDominantPairAlgebra.radiusNumerator, GaussianRootAlgebra.re_scale,
        GaussianRootAlgebra.im_scale, GaussianRootAlgebra.re_one, GaussianRootAlgebra.im_one,
        ComplexLogarithmRemainder.eval_re_code, ComplexLogarithmRemainder.eval_im_code, ZT.toZ_ofNat] <;>
      (try ipra_simps) <;> ring
  exact canonical_unique _ _ x one (ofGaussian_canonical _ _ (le_refl _))
    (ofGaussian_canonical _ _ (le_refl _)) (le_refl _)
    (represents_congr (.eqRefl _) e (.eqRefl _)
      (GaussianDominantPairAlgebra.radius_represents (anchor J) one (le_refl _)))
    (GaussianRationalNaturalScale.natural_point_represents (anchor J))

private theorem centered_at_anchor (J : PTm n) :
    Γ ⊢[PRAAx] centeredQuery J (anchor J) one zero zero one ≐ qzero := by
  have coord : Γ ⊢[PRAAx] RawCharacterWeightedPhaseAgreement.coordinate (anchor J) one zero zero one ≐
      GaussianRationalNaturalScale.naturalPoint (anchor J) :=
    (GaussianRationalSyntheticDivision.qadd_congr (weight_at_anchor J) ordinate_zero).eqTrans
      ((GaussianRationalLinearProduct.qadd_commutative _ qzero).eqTrans
        (GaussianRationalSyntheticDivision.qzero_add _ (ofGaussian_canonical _ _ (le_refl _))))
  exact (GaussianRationalSyntheticDivision.qsub_congr coord (.eqRefl _)).eqTrans
    (GaussianCoefficientNormOrder.qsub_self (GaussianRationalNaturalScale.naturalPoint (anchor J)))

private theorem raw_source (q b J : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (hb : Γ ⊢[PRAAx] lt b (count q)) :
    Γ ⊢[PRAAx] RawCharacterCauchyName.source q b (anchor J) one zero zero one zero := by
  have hunit : Γ ⊢[PRAAx] le one (two*anchor J) :=
    Common.one_le_mul _ _ Common.one_le_two (anchor_positive J)
  have hz : Γ ⊢[PRAAx] ComplexPhase.coefficient zero zero one ≐ qzero :=
    (GaussianRationalSyntheticDivision.qzero_add (qnegative qzero) (qnegative_canonical qzero)).eqSymm.eqTrans
      (GaussianCoefficientNormOrder.qsub_self qzero)
  exact .andI (Common.one_le_of_pos hq) (.andI hb (.andI (le_refl one)
    (.andI hunit (.andI (le_refl one) (bound_congr hz.eqSymm (.eqRefl _) (.eqRefl _)
      (zero_bound zero one (le_refl one)))))))

private theorem source_at_anchor (q b J : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (hb : Γ ⊢[PRAAx] lt b (count q)) :
    Γ ⊢[PRAAx] RetainedWideEvaluatorAgreement.source q b J (anchor J) one zero zero one zero :=
  .andI (raw_source q b J hq hb)
    (bound_congr (centered_at_anchor J).eqSymm (.eqRefl _) (.eqRefl _)
      (zero_bound (wideRadiusNumerator J) (num 128) (Common.one_le_succ (num 127))))

def taylorData (q b J : PTm n) : PTm n := RetainedTaylorEvaluationName.data q b J qzero
def rawData (q b J : PTm n) : PTm n := RawCharacterGrowingWeightName.data q b (anchor J) one zero zero one zero

ipra_subst taylorData [subst_qzero]
ipra_subst rawData [subst_anchor,one]

def comparisonCost : PTm n :=
  let R : PTm n := pw (num 3) (num 8)
  productBudget+(R+(R+productBudget))+R

/-- The original Taylor and raw evaluators give the same Gaussian name at
the report's integral center, with independent observations at every pair of precisions. -/
theorem cross_agreement (q b J : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (hb : Γ ⊢[PRAAx] lt b (count q)) :
    Γ ⊢[PRAAx] crossEquivalent RetainedTaylorEvaluationName.nameF RawCharacterGrowingWeightName.nameF
      (taylorData q b J) (rawData q b J) := by
  have htaylor : Γ ⊢[PRAAx] RetainedLocalEvaluatorAgreement.taylorData q b J (anchor J) one zero zero one ≐
      taylorData q b J :=
    congrPairT (.eqRefl _) (congrPairT (.eqRefl _) (centered_at_anchor J))
  exact GaussianNameEquivalence.cross_data_congr _ _ _ _ _ _ htaylor (.eqRefl _)
    (RetainedWideEvaluatorAgreement.cross_agreement q b J (anchor J) one zero zero one zero
      (source_at_anchor q b J hq hb))

theorem agreement_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 3
    (((var 0) ≐ succ (pred (var 0))) ⟶ (lt (var 1) (count (var 0)) ⟶
      crossEquivalent RetainedTaylorEvaluationName.nameF RawCharacterGrowingWeightName.nameF
        (taylorData (var 0) (var 1) (var 2)) (rawData (var 0) (var 1) (var 2)))) :=
  closeUniv 3 (.impI (.impI (cross_agreement _ _ _ Prf.hyp1 Prf.hyp0)))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedAnchorEvaluatorAgreement
