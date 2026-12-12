import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassNativeDimension

/-! Evaluate the minors of the two by two trace determinant
using the scalar Laplace expansion. This avoids unfolding the
permutation evaluator at any large encoded entry. -/

set_option autoImplicit false
set_option maxHeartbeats 155000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborCoefficientCount

open_ipra
open LeanProofs.IPRA.Analysis

open GaussianRationalHorner (qmul subst_qmul)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open SourceCoefficientReductionSignedScalar (signed signed_congr_parts subst_signed)
open SpreadNeighborSeries.Family.Regular (Structure forms targets)
open SpreadNeighborSquareShell (trace subst_trace value subst_value shell subst_shell)
open SpreadNeighborTraceFamily (Family)
open SpreadNeighborRankWeights (Program)
open SpreadMatrixTrace (same subst_same)
open SpreadNeighborObservation
open SpreadNeighborObservation.Basis (traces functional traceMatrix subst_traceMatrix traceTargets)
variable {n : ℕ} {Γ : List (Fm PTm n)}

open GaussianRationalSyntheticDivision (qadd_congr qzero_add qone)
open GaussianScalarDeterminant (scalarDet scalar_det_canonical)
open GaussianScalarDeterminantLastRowProduct (minorTable minor_lookup)
open GaussianScalarDeterminantLaplace (unitSign sign_bit_even sign_bit_odd last_row_expansion
  expansion_body_at expansionBody)
open LeanProofs.IPRA.Foundations.RuntimePermutationDeletion (slot_after)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open SpreadNeighborTriangularBasis (empty)
open SourceCoefficientReductionSignedScalar (signed_one signed_canonical signed_mul signed_congr signed_neg)

theorem diagonal_sign (p : PTm n) :
    Γ ⊢[PRAAx] unitSign (p+p) ≐ signed one zero :=
  (sign_bit_even _ ((congrAp1 parF (by ipra_ring)).eqTrans (par_double p))).eqTrans signed_one.eqSymm

theorem minus_sign :
    Γ ⊢[PRAAx] unitSign ((one : PTm n)+zero) ≐ signed zero one := by
  refine (sign_bit_odd _ ((congrAp1 parF (by ipra_ring)).eqTrans (par_double_succ zero))).eqTrans ?_
  exact (MetricTactics.qnegative_congr signed_one.eqSymm).eqTrans (signed_neg _ _)

theorem minus_times {a b c u v : PTm n}
    (h : Γ ⊢[PRAAx] a ≐ signed zero one)
    (j : Γ ⊢[PRAAx] b ≐ signed u zero)
    (k : Γ ⊢[PRAAx] c ≐ signed v zero) :
    Γ ⊢[PRAAx] qmul (qmul a b) c ≐ signed zero (u*v) :=
  (qmul_congr ((qmul_congr h j).eqTrans (signed_mul _ _ _ _)) k).eqTrans
    ((signed_mul _ _ _ _).eqTrans (signed_congr (by ipra_ring)))

theorem times_signed {a b c u v : PTm n}
    (h : Γ ⊢[PRAAx] a ≐ signed one zero)
    (j : Γ ⊢[PRAAx] b ≐ signed u zero)
    (k : Γ ⊢[PRAAx] c ≐ signed v zero) :
    Γ ⊢[PRAAx] qmul (qmul a b) c ≐ signed (u*v) zero :=
  (qmul_congr ((qmul_congr h j).eqTrans (signed_mul _ _ _ _)) k).eqTrans
    ((signed_mul _ _ _ _).eqTrans (signed_congr (by ipra_ring)))

theorem singleton {A a : PTm n} (e : Γ ⊢[PRAAx] cell A zero zero ≐ signed a zero) :
    Γ ⊢[PRAAx] scalarDet A one ≐ signed a zero := by
  have r := times_signed (diagonal_sign zero) e ((empty (minorTable A zero zero)).eqTrans signed_one.eqSymm)
  refine (last_row_expansion _ _).eqTrans ((GaussianRationalFiniteSum.sum_succ _ _ _).eqTrans
    ((qadd_congr (GaussianRationalFiniteSum.sum_zero _ _) ?_).eqTrans (qzero_add _ (signed_canonical _ _))))
  exact (expansion_body_at _ _ _).eqTrans (r.eqTrans (signed_congr (by ipra_ring)))

theorem left_minor {A b : PTm n} (e : Γ ⊢[PRAAx] cell A zero one ≐ signed b zero) :
    Γ ⊢[PRAAx] scalarDet (minorTable A one zero) one ≐ signed b zero :=
  singleton ((minor_lookup A one zero zero zero (le_refl one) (le_refl one)).eqTrans
    ((entry_congr (.eqRefl _) (slot_after zero zero (le_refl zero))).eqTrans e))

#print axioms left_minor
#print axioms minus_sign

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborCoefficientCount
