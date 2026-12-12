import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitBesselProbeDiagonal

/-! Evaluate a scalar observation on two row actions. Both traces
use fixed tables. Only the sampled row indices vary with the group element. -/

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
open GaussianRationalPermutationSum (boundedRange subst_boundedRange)
open SpreadGramError (quotient unitFraction)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem probe_crossing (f : PTm 2) (B l F V g u : PTm n)
    (h : Γ ⊢[PRAAx] boundedRange f B (pairT g u)) :
    Γ ⊢[PRAAx] inst2 (character (probe (operators f))) g
      (pairT l (probeData V F B l (pairT B u))) ≐ crossing f B l F V (pairT g u) := by
  refine (character_at _ _ _ _).eqTrans (Prf.eqTrans ?_ (crossed_rows f B l F V g u h))
  ipra_congr (tr (var 0) (var 1) : PTm 2)
    with [probe_at (operators f) g V F B l (pairT B u),Prf.eqRefl l]

theorem amplitude_crossing (f : PTm 2) (M d H g y : PTm n)
    (h : Γ ⊢[PRAAx] boundedRange f M (pairT g y)) :
    Γ ⊢[PRAAx] inst2 (character (amplitude (operators f))) g
      (pairT d (frameData H M d (pairT M y))) ≐ crossing f M d H H (pairT g y) := by
  refine (character_at _ _ _ _).eqTrans (Prf.eqTrans ?_ (crossed_rows f M d H H g y h))
  ipra_congr (tr (var 0) (var 1) : PTm 2)
    with [amplitude_at (operators f) g H M d (pairT M y),Prf.eqRefl d]

theorem signal_value (A C : PTm 2) (J d x z g a c : PTm n)
    (hd : Γ ⊢[PRAAx] le one (J*d))
    (ha : Γ ⊢[PRAAx] inst2 A g x ≐ a) (hc : Γ ⊢[PRAAx] inst2 C g z ≐ c) :
    Γ ⊢[PRAAx] qsub (qmul (naturalPoint J) a) c ≐
      qmul (naturalPoint (J*d)) (inst2 (signal A C) g (signalData J d x z)) := by
  refine (qsub_congr (qmul_congr (.eqRefl _) ha.eqSymm) hc.eqSymm).eqTrans
    (Prf.eqTrans ?_ (qmul_congr (.eqRefl _) (signal_at _ _ _ _ _ _ _)).eqSymm)
  unfold quotient unitFraction naturalPoint
  ipra_gauss_eq with [hd]

def survey (f t : PTm 2) (J d H M y B l F V u g : PTm n) :=
  qsub (qmul (naturalPoint J) (crossing f M d H H (pairT g y)))
    (crossing t B l F V (pairT g u))

ipra_subst survey

theorem survey_value (f t : PTm 2) (J d H M y B l F V u g : PTm n)
    (hd : Γ ⊢[PRAAx] le one (J*d))
    (hf : Γ ⊢[PRAAx] boundedRange f M (pairT g y))
    (ht : Γ ⊢[PRAAx] boundedRange t B (pairT g u)) :
    let a := observedAt J d (frameData H M d (pairT M y)) V F B l (pairT B u)
    Γ ⊢[PRAAx] survey f t J d H M y B l F V u g ≐ qmul (naturalPoint (J*d))
      (inst2 (observations (amplitude (operators f)) (operators t)) g a) :=
  signal_value _ _ _ _ _ _ _ _ _ hd (amplitude_crossing f M d H g y hf)
    (probe_crossing t B l F V g u ht)

#print axioms probe_crossing
#print axioms amplitude_crossing
#print axioms signal_value
#print axioms survey_value

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel
