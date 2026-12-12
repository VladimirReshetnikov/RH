import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitBesselProbePrime

/-! Read the trace against a row permutation as a sum of one entry
per row of a fixed product. Only the range of the row map is needed. -/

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
open SpreadMatrixTrace (diagonal_at)
open SpreadRestriction (select subst_select select_at)
open SpreadOrthogonalProjector (product_canonical)
open GaussianRationalFiniteSum (sum subst_sum)
open GaussianTranslatedNonconstant (recode_eq)
open GaussianRationalPermutationSum (boundedRange subst_boundedRange range_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def along (f : PTm 2) : PTm 2 :=
  cell (fstT (var 1)) (inst2 f (var 0) (sndT (var 1))) (var 0)

def crossing (f : PTm 2) (B l F V u : PTm n) :=
  sum (along f) B (pairT (rightMap F (adjoint V B l) B l B) u)

ipra_subst crossing

theorem along_at (f : PTm 2) (i R u : PTm n) :
    Γ ⊢[PRAAx] inst2 (along f) i (pairT R u) ≐ cell R (inst2 f i u) i := by
  change Γ ⊢[PRAAx] Syn.subst ![i,pairT R u] (along f) ≐ _
  simp only [along,subst_cell,subst_inst2,subst_fstT,subst_sndT,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_congr (cell (var 0) (var 1) (var 2) : PTm 3)
    with [fst_pair (Γ := Γ) R u,congrInst2 f (Prf.eqRefl i) (snd_pair R u),Prf.eqRefl i]

theorem crossing_trace (f : PTm 2) (B l F V u : PTm n)
    (h : Γ ⊢[PRAAx] boundedRange f B u) :
    Γ ⊢[PRAAx] tr (rightMap (select f B B u) (rightMap F (adjoint V B l) B l B) B B B) B ≐
      crossing f B l F V u := by
  unfold crossing tr
  ipra_qsum_congr [hi] with [h] using [subst_select,subst_adjoint,subst_rightMap,subst_boundedRange]
  simp only [diagonal_at]
  have hk := range_at _ _ _ _ h hi
  exact (select_at f _ _ _ _ _ _ _ hi hi hk).eqTrans
    ((recode_eq _ (product_canonical _ _ _ _ _ _ _ hk hi)).eqTrans (along_at f _ _ _).eqSymm)

theorem crossed_rows (f : PTm 2) (B l F V g u : PTm n)
    (h : Γ ⊢[PRAAx] boundedRange f B (pairT g u)) :
    Γ ⊢[PRAAx] tr (rightMap (adjoint V B l)
      (inst2 (moved (operators f)) g (frameData F B l (pairT B u))) l B l) l ≐
        crossing f B l F V (pairT g u) := by
  ipra_rw [moved_at,operator_at] using [subst_tr,subst_rightMap]
  exact (SpreadMatrixTrace.cyclic _ _ _ _).eqTrans
    ((trace_eq (SpreadMatrixTrace.assoc _ _ _ _ _ _ _)).eqTrans (crossing_trace f _ _ _ _ _ h))

#print axioms along_at
#print axioms crossing_trace
#print axioms crossed_rows

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel
