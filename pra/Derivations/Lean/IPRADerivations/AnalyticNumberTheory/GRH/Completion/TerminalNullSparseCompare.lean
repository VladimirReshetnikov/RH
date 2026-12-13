import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSparseTerms
import IPRADerivations.Core.SumTactics

/-! Match the two finite sums on their common interval. The longer sum has a zero tail on either side of the comparison. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open GaussianRationalLowCoefficientConvolution
  (exponentCoefficient subst_exponentCoefficient exponent_outside)
open HeckeColengthResidueSums (weightedVector subst_weightedVector weighted_vector_at
  weightedCoordinate coordinateBody coordinate_body_at weighted_coordinate_single)
open HeckeColengthResidueUnitSearch (coordinateVector coordinate_vector_at subst_coordinateVector)
open HeckeColengthResidueAlgebra (product_congr packed_vectors_eq_of_entries)
open Primes (prime)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem compare_sparse_prefix (q F W A B d e k r : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hw : Γ ⊢[PRAAx] le one W)
    (hl : Γ ⊢[PRAAx] lt (W*k) F) (hr : Γ ⊢[PRAAx] le r k) :
    Γ ⊢[PRAAx] rem (ap2 (sumF sparseTerms) (succ r) (sparseParams q F W A B d e k)) q ≐
      rem (ap2 (sumF liftConvolutionBody) (succ r) (liftConvolutionData q A B d e k)) q := by
  apply rem_sum_congr _ _ _ _ _ (Common.pos_of_one_le hq)
  ipra_enter [hi] with [hq,hw,hl,hr] using [subst_sparseParams,subst_liftConvolutionData]
  exact sparse_term_low _ _ _ _ _ _ _ _ _ hq hw hl (le_trans (Common.le_of_lt_succ hi) hr)

theorem compare_sparse (q F W A B d e k : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hw : Γ ⊢[PRAAx] le one W)
    (hl : Γ ⊢[PRAAx] lt (W*k) F) :
    Γ ⊢[PRAAx] entry (sparseRows q F W A B d e) (W*k) ≐
      rem (ap2 (sumF liftConvolutionBody) (succ k) (liftConvolutionData q A B d e k)) q := by
  refine (weighted_vector_at sparseWeight sparseRow _ _ _ _ _ hl).eqTrans ?_
  change Γ ⊢[PRAAx] rem (ap2 (sumF sparseTerms) (succ d) (sparseParams q F W A B d e k)) q ≐ _
  ipra_cases (lt_or_le d k) as [high,low] with [hq,hw,hl]
  · refine (compare_sparse_prefix _ _ _ _ _ _ _ _ _ hq hw hl (le_of_lt high)).eqTrans ?_
    refine (congrAp2 remF (SumTactics.sum_cut_at_bounded liftConvolutionBody
      (Order.succ_le_succ (le_of_lt high)) ?_) (.eqRefl q)).eqSymm
    ipra_enter [_hi] using [subst_liftConvolutionData]
    exact convolution_high _ _ _ _ _ _ _ (le_add_right _ _)
  · refine .eqTrans ?_ (compare_sparse_prefix _ _ _ _ _ _ _ _ k hq hw hl (le_refl _))
    refine congrAp2 remF (SumTactics.sum_cut_at_bounded sparseTerms (Order.succ_le_succ low) ?_) (.eqRefl q)
    ipra_enter [_hi] with [hw,hl] using [subst_sparseParams]
    exact sparse_term_high _ _ _ _ _ _ _ _ _ hw hl (le_add_right _ _)

#print axioms compare_sparse_prefix
#print axioms compare_sparse

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
