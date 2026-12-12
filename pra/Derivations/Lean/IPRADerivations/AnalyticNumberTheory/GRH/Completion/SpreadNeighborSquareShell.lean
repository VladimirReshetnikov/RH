import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborColumn

/-! Bounds for the actual square-shell vectors.

All components of the norm are tested in the specified trace
basis. The zeroth is the positive trace. Only its target value
and the dual Gram diagonal require size bounds. The targets use
the scaling of the ambient forms, so if these are scaled by p²
the trace of the required norm p² has the same extra factor. -/

set_option autoImplicit false
set_option maxHeartbeats 380000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSquareShell

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianTranslatedNonconstant (recode)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalRightMapRank (rightMap right_map_cell subst_rightMap)
open GaussianRationalRightMapComposition (left_inverse_map_at)
open GaussianRationalSyntheticDivision (qmul_congr qadd_congr)
open GaussianRationalSyntheticCoefficientValues (qmul_recode_right)
open GaussianRationalMatrixFiniteSums (scalar_body_at subst_scalarData)
open GaussianRationalConjugation (point point_congr point_add point_zero point_canonical)
open GaussianRationalMetric (qsub)
open GaussianRationalNaturalScale (naturalPoint)
open GaussianPositiveRealArithmetic (positive positive_congr)
open SpreadOrthogonalProjector (adjoint subst_adjoint adjoint_at)
open SpreadMatrixTrace (read)
open SpreadNeighborGramGap (sub_congr turn_congr)
open SpreadNeighborMixedGram (mixed reflected estimate)
open SpreadNeighborColumn (canonical subst_canonical integral subst_integral at_entry_zero at_index bound)
open SpreadNeighborTraceForm (pull subst_pull)
open SpreadNeighborGramFrame (frame subst_frame transported real)
open SpreadNeighborInverseBound (pull_same)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def trace (T : PTm 2) (j x : PTm n) := inst2 T j (pairT zero x)

def value (T : PTm 2) (j N X x : PTm n) :=
  cell (pull (trace T j x) X N) zero zero

def shell (T V : PTm 2) (M N X x : PTm n) :=
  integral X N ⋏ Fm.all (lt (var 0) (Syn.shift M) ⟶
    value T (var 0) (Syn.shift N) (Syn.shift X) (Syn.shift x) ≐ inst2 V (var 0) (Syn.shift x))

ipra_subst trace
ipra_subst value [subst_cell,subst_pull,subst_trace]
ipra_subst shell [Syn.subst_shift,Syn.shift_subst,subst_integral,subst_value]

variable {N M X x H U L C j : PTm n} {T V : PTm 2}

theorem component (h : Γ ⊢[PRAAx] shell T V M N X x) (hj : Γ ⊢[PRAAx] lt j M) :
    Γ ⊢[PRAAx] value T j N X x ≐ inst2 V j x := by
  have a := h.andE₂
  ipra_elim a at j with [hj] using [subst_value]

theorem invariant_column (A X : PTm n) (hn : Γ ⊢[PRAAx] lt zero N)
    (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] cell (rightMap A (canonical X N) N N N) j zero ≐
      cell (rightMap A X N N N) j zero := by
  refine (right_map_cell _ _ _ _ _ _ _ hj hn).eqTrans
    (.eqTrans ?_ (right_map_cell _ _ _ _ _ _ _ hj hn).eqSymm)
  refine GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ ?_
  ipra_enter [hk] using [subst_scalarData,subst_canonical]
  exact (scalar_body_at _ _ _ _ _).eqTrans ((qmul_congr (.eqRefl _) (at_entry_zero _ hk)).eqTrans
    ((qmul_recode_right _ _).eqTrans (scalar_body_at _ _ _ _ _).eqSymm))

theorem invariant (A X : PTm n) (hn : Γ ⊢[PRAAx] lt zero N) :
    Γ ⊢[PRAAx] cell (pull A (canonical X N) N) zero zero ≐ cell (pull A X N) zero zero := by
  refine (right_map_cell _ _ _ _ _ _ _ hn hn).eqTrans
    (.eqTrans ?_ (right_map_cell _ _ _ _ _ _ _ hn hn).eqSymm)
  refine GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ ?_
  ipra_enter [hk] with [hn] using [subst_scalarData,subst_canonical,subst_adjoint,subst_rightMap]
  have e := (point_congr (at_entry_zero (Syn.shift X) hk)).eqTrans ((point_add _ _).eqTrans
    ((qadd_congr point_zero (.eqRefl _)).eqTrans (GaussianRationalSyntheticDivision.qzero_add _ (point_canonical _))))
  have a := (adjoint_at _ _ _ _ _ hk hn).eqTrans (e.eqTrans (adjoint_at _ _ _ _ _ hk hn).eqSymm)
  exact (scalar_body_at _ _ _ _ _).eqTrans ((qmul_congr a (invariant_column _ _ hn hk)).eqTrans
    (scalar_body_at _ _ _ _ _).eqSymm)

theorem retains (hn : Γ ⊢[PRAAx] lt zero N) (h : Γ ⊢[PRAAx] shell T V M N X x) :
    Γ ⊢[PRAAx] shell T V M N (canonical X N) x := by
  refine .andI (SpreadNeighborColumn.retains h.andE₁) ?_
  ipra_enter [hj] with [hn,h] using [subst_shell,subst_canonical,subst_value]
  exact (invariant _ _ hn).eqTrans (component h hj)

theorem bounded (hm : Γ ⊢[PRAAx] lt zero M) (hn : Γ ⊢[PRAAx] lt zero N)
    (f : Γ ⊢[PRAAx] frame (trace T zero x) H U L N C)
    (price : Γ ⊢[PRAAx] positive (qsub (naturalPoint C) (inst2 V zero x)))
    (h : Γ ⊢[PRAAx] shell T V M N X x) :
    Γ ⊢[PRAAx] le (canonical X N) (bound N C) := by
  have row := read (transported (Γ := Γ) H X L N) hn hn
  have r := row.eqTrans ((read (pull_same X f.andE₁) hn hn).eqSymm.eqTrans (component h hm))
  have d := positive_congr (sub_congr (.eqRefl _) r.eqSymm) price
  refine SpreadNeighborColumn.bounded _ _ _ ?_
  ipra_enter [hi] with [hn,f,d,h] using [subst_frame,subst_trace,subst_shell,subst_cell,
    SpreadOrthogonalProjector.subst_gram,subst_rightMap,GaussianPositiveRealArithmetic.subst_positive,
    GaussianRationalMetric.subst_qsub,GaussianRationalNaturalScale.subst_naturalPoint,
    SpreadNeighborCodeBound.subst_scalar]
  have z := at_index h.andE₁ hi
  have a := left_inverse_map_at _ _ (Syn.shift X) _ _ _ _ _ f.andE₂.andE₁ hi hn
  have b := (reflected _ _ _ _ _ _ hi hn).eqSymm.eqTrans ((point_congr a).eqTrans (real z))
  refine SpreadNeighborCodeBound.code z (SpreadNeighborSignedBound.entry z fun neg => ?_)
  exact positive_congr (sub_congr (.eqRefl _) (qadd_congr (turn_congr neg a) (turn_congr neg b)))
    (estimate neg _ _ _ _ _ _ _ hi hn (SpreadNeighborGramFrame.at_index f.andE₂.andE₂ hi) d)

#print axioms retains
#print axioms bounded

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSquareShell
