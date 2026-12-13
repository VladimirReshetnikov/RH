import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSparseOrigin
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSparseLinear

/-! Multiplication by a basis power shifts every monomial in the sum. The bound at the upper degree prevents reduction by the monic relation. -/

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

theorem multiply_shift (p F S H W B e u : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hw : Γ ⊢[PRAAx] le one W)
    (fit : Γ ⊢[PRAAx] lt (W*(u+e)) F) :
    let q := pw p (succ H)
    Γ ⊢[PRAAx] liftMul p F S H (coordinateVector F (W*u)) (polynomialVector q F W B e) ≐
      shiftSum q F W B e u := by
  intro q
  have hF := le_trans (Common.one_le_succ _) fit
  refine (product_congr _ _ _ (.eqRefl _) (shift_origin q F W B e hw).eqSymm).eqTrans ?_
  unfold shiftSum
  refine lift_weighted _ _ _ _ p F S H _ _ _ _ hp hF ?_
  dsimp only [q]
  ipra_enter [hi] with [hp,fit] using [Fermat.subst_prime,subst_coordinateVector,subst_shiftData]
  ipra_scope i sh Δ shifting [p,F,S,H,W,B,e,u]
  let Q := pw p' (succ H')
  refine .andI ((shift_weight Q F' W' B' e' zero i).eqTrans (shift_weight _ _ _ _ _ _ _).eqSymm) ?_
  have term := (shift_cell (Γ := Δ) Q F' W' B' e' zero i).eqTrans
    (monomial_congr F' (congrMul (.eqRefl W') (zero_add i)))
  have low := lt_of_le_of_lt (mul_le_mul_left W'
    (add_le_add_left u' (Common.le_of_lt_succ hi))) fit
  have split : Δ ⊢[PRAAx] W'*(u'+i) ≐ W'*u'+W'*i := by ipra_ring
  refine (product_congr _ _ _ (.eqRefl _) term).eqTrans ?_
  exact (lift_mul_monomial p' F' S' H' _ _ hp (lt_congr split (.eqRefl _) low)).eqTrans
    ((monomial_congr F' split.eqSymm).eqTrans (shift_cell Q F' W' B' e' u' i).eqSymm)

#print axioms multiply_shift

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
