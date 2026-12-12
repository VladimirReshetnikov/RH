import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceObservedValue

/-! A separate positive linear observation supplies the
finite shell bound. The equations may therefore remain in
coefficient coordinates where the Fourier probes are primitive. -/

set_option autoImplicit false
set_option maxHeartbeats 250000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborObservation

open_ipra
open LeanProofs.IPRA.Analysis

open GaussianRationalHorner (qmul subst_qmul)
open GaussianRationalPowerAlgebra (qmul_commutative commute_nested)
open GaussianReciprocalHorner (qmul_associative)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalFiniteSum (sum subst_sum termsEqual multiply_body_at sum_multiply)
open GaussianRationalFubini (row column row_entry column_entry row_sum_at column_sum_at)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalMatrixFiniteSums (scalarBody scalarData subst_scalarData scalar_body_at)
open GaussianRationalRightMapRank (rightMap subst_rightMap right_map_cell)
open SpreadNeighborSquareShell (trace subst_trace value subst_value)
variable {n : ℕ} {Γ : List (Fm PTm n)}

open SpreadNeighborSquareShell (shell subst_shell)
open GaussianRationalRightMapComposition (left_inverse_map_at)
open GaussianRationalSyntheticDivision (qmul_congr qadd_congr)
open GaussianRationalSyntheticCoefficientValues (qmul_recode_right)
open GaussianRationalMatrixFiniteSums (scalar_body_at subst_scalarData)
open GaussianRationalConjugation (point point_congr point_add point_zero point_canonical)
open GaussianRationalMetric (qsub)
open GaussianRationalNaturalScale (naturalPoint)
open GaussianPositiveRealArithmetic (positive positive_congr)
open SpreadOrthogonalProjector (adjoint subst_adjoint adjoint_at)
open SpreadNeighborGramGap (sub_congr turn_congr)
open SpreadNeighborMixedGram (mixed reflected estimate)
open SpreadNeighborColumn (canonical subst_canonical integral subst_integral at_entry_zero at_index bound)
open SpreadNeighborTraceForm (pull subst_pull)
open SpreadNeighborGramFrame (frame subst_frame transported real)
open SpreadNeighborInverseBound (pull_same)

theorem bounded (T V W : PTm 2) (O M N X x H U L C : PTm n) (hn : Γ ⊢[PRAAx] lt zero N)
    (f : Γ ⊢[PRAAx] frame O H U L N C)
    (e : Γ ⊢[PRAAx] observes (actual T) W O N M x)
    (price : Γ ⊢[PRAAx] positive (qsub (naturalPoint C) (sum (expected V W) M x)))
    (h : Γ ⊢[PRAAx] shell T V M N X x) :
    Γ ⊢[PRAAx] le (canonical X N) (bound N C) := by
  have row := SpreadMatrixTrace.read (transported (Γ := Γ) H X L N) hn hn
  have r := row.eqTrans ((SpreadMatrixTrace.read (pull_same X f.andE₁) hn hn).eqSymm.eqTrans (observed_value T V W _ _ _ _ _ hn e h))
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


open LeanProofs.IPRA.Foundations.FilteredEnumeration (equalizer_factor)
open SpreadNeighborShellList (position size vector)
open SpreadNeighborShellCheck (test complete)
open SpreadNeighborColumn (idempotent)

theorem coverage (T V W : PTm 2) (O M N X x H U L C : PTm n)
    (hn : Γ ⊢[PRAAx] lt zero N)
    (f : Γ ⊢[PRAAx] frame O H U L N C)
    (e : Γ ⊢[PRAAx] observes (actual T) W O N M x)
    (price : Γ ⊢[PRAAx] positive (qsub (naturalPoint C) (sum (expected V W) M x)))
    (h : Γ ⊢[PRAAx] shell T V M N X x) :
    let r := position T V M N X x
    Γ ⊢[PRAAx] lt r (size T V M N C x) ⋏ vector T V M N C x r ≐ canonical X N := by
  intro r
  have b := bounded _ _ _ _ _ _ _ _ _ _ _ _ hn f e price h
  refine equalizer_factor (test T V) zero (Common.succ_le_succ b) ?_
  have g := complete (idempotent X N) (SpreadNeighborSquareShell.retains hn h)
  simpa only [inst2,PTm.subst_zero] using g

#print axioms bounded
#print axioms coverage

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborObservation
