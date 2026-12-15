import IPRADerivations.Core.InductTactics
import IPRADerivations.Algebra.FiniteAlgebra.ResidueVectorSumFold

/-! Read an open coordinate of a vector sum through its literal finite summand program. -/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthResidueVectorSumReading

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open HeckeColengthResidueAdd (sum_vector_at)
open HeckeColengthResidueVectorSumFold
  (residueVectorSumFold subst_residueVectorSumFold residue_vector_sum_fold_zero residue_vector_sum_fold_succ)
open HeckeColengthResidueZeroFold (packed_zero_coordinates)
open TerminalJetResidueProducts (zero_coordinates_at)
open TerminalRowMultiplicity (digitRows)

set_option autoImplicit false
set_option maxHeartbeats 570000

variable {k : ℕ} {Γ : List (Fm PTm k)}

/-- Folding additions in the residue basis agrees with the ordinary finite
sum of the coordinate terms, reduced once at the original modulus. -/
theorem residue_vector_sum_fold_at (f g : PTm 2) (q D N x y l : PTm k)
    (hq : Γ ⊢[PRAAx] le one q) (hl : Γ ⊢[PRAAx] lt l D)
    (reads : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift N) ⟶ inst2 g (var 0) (Syn.shift y) ≐
      entry (inst2 f (var 0) (Syn.shift x)) (Syn.shift l))) :
    Γ ⊢[PRAAx] entry (residueVectorSumFold f q D N x) l ≐ rem (ap2 (sumF g) N y) q := by
  ipra_induct_upto N using [subst_entry,subst_residueVectorSumFold,rem]
  · refine (entry_congr (residue_vector_sum_fold_zero _ _ _ _) (.eqRefl _)).eqTrans ?_
    exact (zero_coordinates_at _ _ _ (packed_zero_coordinates q D) hl).eqTrans
      ((congrAp2 remF (sum_zero g y) (.eqRefl q)).eqTrans (rem_zero q)).eqSymm
  · ipra_step [ih,hi] with [hq,hl] using [subst_entry,subst_residueVectorSumFold,rem]
    have pos := Common.pos_of_one_le hq
    have read := reads.allOpen.wk2.impE hi
    refine (entry_congr (residue_vector_sum_fold_succ _ _ _ _ _) (.eqRefl _)).eqTrans
      ((sum_vector_at _ _ _ _ _ hl).eqTrans ?_)
    refine (congrAp2 remF (congrAdd ih read.eqSymm) (.eqRefl _)).eqTrans ?_
    exact (rem_add_congr pos (rem_rem' _ pos) (.eqRefl _)).eqTrans
      (congrAp2 remF (sum_succ' g _ _).eqSymm (.eqRefl _))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthResidueVectorSumReading
