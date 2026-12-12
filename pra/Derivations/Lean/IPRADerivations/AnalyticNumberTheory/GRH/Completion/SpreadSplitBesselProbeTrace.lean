import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitBesselProbeMatrix

/-! Read the energy of the discarded frame from the single
weighted sum of the original traces. The factor 32 is the square
of the amplitude scale divided by the coefficient scale. -/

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
open SpreadClassPairing (trace_combination)
open SpreadMatrixTrace (diagonal_at)
open GaussianRationalNaturalScale (natural_point_mul)
open SpreadRamifiedBudget (accuracy)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem scaled_trace (A : PTm 2) (G d b P a : PTm n) :
    Γ ⊢[PRAAx] tr (dilate (combination firstRow A G d P a) d (accuracy b*accuracy b)) d ≐
      qmul (naturalPoint (num 32)) (tr (combination coeff A G d (pairT (coefficient b) P) a) d) := by
  have s : Γ ⊢[PRAAx] naturalPoint (accuracy b*accuracy b) ≐
      qmul (naturalPoint (num 32)) (naturalPoint (coefficient b)) := by
    refine Prf.eqTrans ?_ (natural_point_mul _ _).eqSymm
    ipra_congr (naturalPoint (var 0) : PTm 1) with [normalization (Γ := Γ) b]
  unfold tr
  ipra_qsum_congr [hi] with [s] using [subst_dilate,subst_combination,accuracy,coefficient,subst_naturalPoint]
  simp only [diagonal_at]
  refine (dilate_at _ _ _ _ _ hi hi).eqTrans (Prf.eqTrans ?_
    (qmul_congr (.eqRefl _) (scale_first A _ _ _ _ _ _ _ hi hi)).eqSymm)
  exact (qmul_congr s (.eqRefl _)).eqTrans
    (GaussianReciprocalHorner.qmul_associative _ _ _)

theorem compressed_trace (A : PTm 2) (G d b P a M X : PTm n)
    (ha : Γ ⊢[PRAAx] compressed A G P b d a M X) :
    Γ ⊢[PRAAx] massSq X M d ≐ qmul (naturalPoint (num 32))
      (pairing (character A) G (coefficient b) P (pairT d a)) :=
  (trace_eq ha).eqTrans ((scaled_trace _ _ _ _ _ _).eqTrans
    (qmul_congr (.eqRefl _) (trace_combination _ _ _ _ _ _)))

theorem probe_trace (E : PTm 2) (V F G N l P u : PTm n) :
    let Q := combination firstRow E G N P u
    Γ ⊢[PRAAx] SpreadProjectionPairing.pairing V (rightMap Q F N N l) N l ≐
      SpreadGramError.inner firstRow (character (probe E)) G P
        (pairT l (probeData V F N l u)) :=
  (trace_eq (probe_sum firstRow E V F G N l P u)).eqTrans (trace_combination _ _ _ _ _ _)

#print axioms scaled_trace
#print axioms compressed_trace
#print axioms probe_trace

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel
