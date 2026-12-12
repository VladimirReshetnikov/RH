import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitBesselProbeSurvey

/-! Sufficiency of a comparison between two sampled diagonals
and the scaled target value. No division occurs in the test. -/

set_option autoImplicit false
set_option maxHeartbeats 360000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel

open_ipra exports
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalRightMapRank (rightMap subst_rightMap right_map_cell)
open GaussianRationalSyntheticDivision (qmul_congr qadd_congr qsub_congr)
open GaussianRationalHorner (qmul qadd canonical subst_qmul subst_qadd)
open GaussianRationalMetric (qsub subst_qsub)
open GaussianRationalConjugation (point subst_point point_congr)
open GaussianRationalNaturalScale (naturalPoint subst_naturalPoint)
open GaussianPositiveRealArithmetic (positive positive_add positive_multiply positive_congr
  positive_natural subst_positive)
open SpreadProjectionPairing (orthogonal)
open SpreadMatrixCompression renaming energy → massSq, subst_energy → subst_massSq
open SpreadMatrixTrace (same subst_same read chain pre post flip tr subst_tr trace_eq)
open SpreadOrthogonalProjector (adjoint subst_adjoint gram subst_gram)
open SpreadClassPairing (combination subst_combination character character_at coeff symmetrize)
open SpreadGramError (inner subst_inner)
open SpreadLevelScale (coefficient share)
open GaussianRationalMetric (distanceBounded subst_distanceBounded)
open GaussianRationalDistanceOrder (distance_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def surveyErrors (f t R : PTm 2) (G J d H M y B l F V u x L W : PTm n) : Fm PTm n := .all
  (lt (var 0) (Syn.shift G) ⟶
    let a := Syn.shift J * Syn.shift d
    distanceBounded (survey f t (Syn.shift J) (Syn.shift d) (Syn.shift H) (Syn.shift M)
      (Syn.shift y) (Syn.shift B) (Syn.shift l) (Syn.shift F) (Syn.shift V) (Syn.shift u) (var 0))
      (qmul (naturalPoint a) (inst2 R (var 0) (Syn.shift x))) (a*Syn.shift L) (Syn.shift W))

ipra_subst surveyErrors [Syn.subst_shift,Syn.shift_subst]

theorem survey_bound (f a t c R : PTm 2) (G J d H M y B l F V u z x L W : PTm n)
    (hd : Γ ⊢[PRAAx] le one (J*d)) (hw : Γ ⊢[PRAAx] le one W)
    (hf : Γ ⊢[PRAAx] rowAction f a G M z y)
    (ht : Γ ⊢[PRAAx] rowAction t c G B z u)
    (e : Γ ⊢[PRAAx] surveyErrors f t R G J d H M y B l F V u x L W) :
    let v := observedAt J d (frameData H M d (pairT M y)) V F B l (pairT B u)
    Γ ⊢[PRAAx] closeMeans (observations (amplitude (operators f)) (operators t)) R G L W v x := by
  dsimp only
  unfold closeMeans
  ipra_enter [hg] with [hd,hw,hf,ht] using [subst_rowAction,subst_observedAt,subst_frameData,
    subst_distanceBounded]
  have r := (row_action_at hf hg).andE₁.andE₁
  have s := (row_action_at ht hg).andE₁.andE₁
  refine divide_error _ _ _ _ _ hd hw ?_
  exact distance_congr (survey_value f t _ _ _ _ _ _ _ _ _ _ _ hd r s)
    (.eqRefl _) (.eqRefl _) (.eqRefl _) (e.allOpen.wk.impE hg)

#print axioms survey_bound

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel
