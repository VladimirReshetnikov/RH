import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullLiftSubstGrouped

/-! The collected sum recovers the full lifted evaluation at every live coordinate. -/

set_option autoImplicit false
set_option maxHeartbeats 630000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open HeckeColengthResidueSums (weightedVector subst_weightedVector weighted_vector_at
  weightedCoordinate coordinateBody coordinate_body_at weighted_coordinate_single)
open HeckeColengthResidueAlgebra (product_congr packed_vectors_eq_of_entries product_fold_zero product_fold_succ)
open HeckeColengthPackedMinor (modulus width)
open TerminalJetResidueProducts (rem_sum_factor)
open Primes (prime)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem grouped_prefix (P l z m J R : PTm n) (hm : Γ ⊢[PRAAx] le m (count P))
    (h : Γ ⊢[PRAAx] bounded P R) (hJ : Γ ⊢[PRAAx] lt R J) :
    Γ ⊢[PRAAx] grouped P l z m J ≐
      ap2 (sumF (coordinateBody weights vectors)) m (pairT (pairT P z) l) := by
  ipra_induct_upto m using [subst_grouped]
  · exact (grouped_zero _ _ _ _).eqTrans (sum_zero _ _).eqSymm
  · ipra_step [ih,hi] with [hm,h,hJ] using [subst_bounded,subst_count,subst_grouped]
    have small := lt_of_le_of_lt (bound_at _ _ _ h (lt_of_lt_of_le hi hm)) hJ
    exact (grouped_succ _ _ _ _ _ small).eqTrans ((congrAdd ih (coordinate_at _ _ _ _).eqSymm).eqTrans
      (sum_succ' _ _ _).eqSymm)

theorem read_eval (q F P l z J R : PTm n) (hl : Γ ⊢[PRAAx] lt l F)
    (h : Γ ⊢[PRAAx] bounded P R) (hJ : Γ ⊢[PRAAx] lt R J) :
    Γ ⊢[PRAAx] rem (grouped P l z (count P) J) q ≐ entry (eval q F P z) l :=
  (congrAp2 remF (grouped_prefix _ _ _ _ _ _ (le_refl _) h hJ) (.eqRefl q)).eqTrans
    (weighted_vector_at _ _ _ _ _ _ _ hl).eqSymm

#print axioms grouped_prefix
#print axioms read_eval

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst
