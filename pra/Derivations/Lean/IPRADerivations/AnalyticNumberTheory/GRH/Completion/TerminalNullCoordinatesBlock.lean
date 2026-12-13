import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCoordinatesBlockTerm
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCoordinatesProjected
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCoordinatesStep

/-! Sum one block by factoring out the coordinate of the last vector.
Multiplication by its basis vector is taken in the lifted algebra. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open HeckeColengthResidueSums (weightedVector subst_weightedVector weighted_vector_at
  weightedCoordinate coordinateBody coordinate_body_at weighted_coordinate_single)
open HeckeColengthResidueUnitSearch (coordinateVector coordinate_vector_at subst_coordinateVector)
open HeckeColengthResidueAlgebra (product_congr packed_vectors_eq_of_entries product_fold_zero product_fold_succ)
open HeckeColengthMonicResidueRepack (product_vector_congr_residues)
open HeckeColengthPackedMinor (modulus width)
open TerminalJetResidueProducts (equalResidues subst_equalResidues rem_sum_factor)
open Primes (prime)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem word_block_sum (p F S H T Q l v : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le one F)
    (hl : Γ ⊢[PRAAx] lt l F) (hv : Γ ⊢[PRAAx] lt v F) :
    let q := pw p (succ H)
    let A := wordVector p F S H T Q
    Γ ⊢[PRAAx] rem (ap2 (sumF (offB wordCoordinate)) (pw F Q) (wordBlock p F S H T Q l v)) q ≐
      rem (inst2 stepCoordinate v (pairT (stepData p F S H A (entry T Q)) l)) q := by
  intro q A
  have hq := pw_one_le (le_trans Common.one_le_two hp.andE₁) (succ H)
  have pos := Common.pos_of_one_le hq
  have e := (projected_vector_sum p F S H Q (coordinateVector F v) T l hp hF hl).eqTrans
    (entry_congr (lift_comm p F S H (coordinateVector F v) A hp hF) (.eqRefl l))
  refine (rem_sum_factor (offB wordCoordinate) projectedTerm (pw F Q) q (entry (entry T Q) v)
    (wordBlock p F S H T Q l v) (pairT (projectData p F S H Q (coordinateVector F v) T) l)
    hq ?_).eqTrans ?_
  · ipra_enter [hw] with [hp,hF,hv] using [Fermat.subst_prime,subst_wordBlock,subst_pairT,
      subst_projectData,subst_coordinateVector,subst_entry]
    exact congrAp2 remF (word_block_term _ _ _ _ _ _ _ _ _ hp hF hv hw) (.eqRefl _)
  · refine Prf.eqTrans ?_ (congrAp2 remF (step_coordinate_at _ _ _ _ _ _ _ _).eqSymm (.eqRefl _))
    exact rem_mul_congr pos (.eqRefl _) (rem_eq_of_eq_rem pos e.eqSymm).eqSymm

#print axioms word_block_sum

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
