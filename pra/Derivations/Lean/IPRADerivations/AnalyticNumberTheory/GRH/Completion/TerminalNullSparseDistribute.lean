import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSparseTranslate
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSparseRows

/-! Expand a product into a weighted sum of shifted polynomials. Only the largest possible sum of exponents needs to fit the lifted algebra. -/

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

theorem sparse_distribute (p F S H W A B d e : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hw : Γ ⊢[PRAAx] le one W)
    (fit : Γ ⊢[PRAAx] lt (W*(d+e)) F) :
    let q := pw p (succ H)
    Γ ⊢[PRAAx] liftMul p F S H (polynomialVector q F W A d) (polynomialVector q F W B e) ≐
      sparseRows q F W A B d e := by
  intro q
  have hF := le_trans (Common.one_le_succ _) fit
  refine (lift_comm p F S H _ _ hp hF).eqTrans ?_
  refine (product_congr _ _ _ (.eqRefl _) (shift_origin q F W A d hw).eqSymm).eqTrans ?_
  unfold shiftSum sparseRows
  refine lift_weighted _ _ _ _ p F S H _ _ _ _ hp hF ?_
  dsimp only [q]
  ipra_enter [hi] with [hp,hw,fit,hF] using [Fermat.subst_prime,subst_shiftData,
    subst_sparseData,subst_polynomialVector]
  ipra_scope i sh Δ shifting [p,F,S,H,W,A,B,d,e]
  let Q := pw p' (succ H')
  refine .andI ((shift_weight Q F' W' A' d' zero i).eqTrans
    (sparse_weight Q F' W' A' B' d' e' i).eqSymm) ?_
  have term := (shift_cell (Γ := Δ) Q F' W' A' d' zero i).eqTrans
    (monomial_congr F' (congrMul (.eqRefl W') (zero_add i)))
  have low := lt_of_le_of_lt (mul_le_mul_left W'
    (add_le_add_right e' (Common.le_of_lt_succ hi))) fit
  refine (lift_comm p' F' S' H' _ _ hp hF).eqTrans ?_
  refine (product_congr _ _ _ term (.eqRefl _)).eqTrans ?_
  exact (multiply_shift p' F' S' H' W' B' e' i hp hw low).eqTrans
    (sparse_row Q F' W' A' B' d' e' i).eqSymm

#print axioms sparse_distribute

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
