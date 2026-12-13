import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSparseRows
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSparseCoefficient

/-! Compare the contribution of a single translated polynomial with its corresponding term of the signed convolution. Terms with offsets above the requested degree vanish. -/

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

def sparseTerms : PTm 2 := coordinateBody sparseWeight sparseRow

def sparseParams (q F W A B d e k : PTm n) := pairT (sparseData q F W A B d e) (W*k)
ipra_subst sparseParams

theorem sparse_term (q F W A B d e k i : PTm n) :
    Γ ⊢[PRAAx] inst2 sparseTerms i (sparseParams q F W A B d e k) ≐
      integerLift q (exponentCoefficient A d i) * entry (shiftSum q F W B e i) (W*k) :=
  (coordinate_body_at sparseWeight sparseRow _ _ _).eqTrans
    (congrMul (sparse_weight _ _ _ _ _ _ _ _) (entry_congr (sparse_row _ _ _ _ _ _ _ _) (.eqRefl _)))

theorem sparse_term_low (q F W A B d e k i : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hw : Γ ⊢[PRAAx] le one W)
    (hl : Γ ⊢[PRAAx] lt (W*k) F) (hi : Γ ⊢[PRAAx] le i k) :
    Γ ⊢[PRAAx] rem (inst2 sparseTerms i (sparseParams q F W A B d e k)) q ≐
      rem (inst2 liftConvolutionBody i (liftConvolutionData q A B d e k)) q := by
  have pos := Common.pos_of_one_le hq
  refine (congrAp2 remF (sparse_term _ _ _ _ _ _ _ _ _) (.eqRefl q)).eqTrans ?_
  refine .eqTrans ?_ (congrAp2 remF (lift_convolution_body_at q A B d e k i).eqSymm (.eqRefl _))
  exact rem_mul_congr pos (.eqRefl _)
    ((congrAp2 remF (shift_at_degree q F W B e i k hw hl hi) (.eqRefl q)).eqTrans
      (Division.rem_idempotent pos))

theorem sparse_term_high (q F W A B d e k i : PTm n) (hw : Γ ⊢[PRAAx] le one W)
    (hl : Γ ⊢[PRAAx] lt (W*k) F) (hi : Γ ⊢[PRAAx] lt k i) :
    Γ ⊢[PRAAx] inst2 sparseTerms i (sparseParams q F W A B d e k) ≐ zero :=
  (sparse_term _ _ _ _ _ _ _ _ _).eqTrans
    (mul_eq_zero_of_right (shift_before q F W B e i k hw hl hi))

theorem convolution_high (q A B d e k i : PTm n) (hi : Γ ⊢[PRAAx] lt d i) :
    Γ ⊢[PRAAx] inst2 liftConvolutionBody i (liftConvolutionData q A B d e k) ≐ zero := by
  refine (lift_convolution_body_at _ _ _ _ _ _ _).eqTrans (mul_eq_zero_of_left ?_)
  ipra_rw [exponent_outside _ _ _ hi,integer_lift_zero] using [subst_integerLift]

#print axioms sparse_term
#print axioms sparse_term_low
#print axioms sparse_term_high
#print axioms convolution_high

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
