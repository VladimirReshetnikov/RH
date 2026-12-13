import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSparseRead
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSparseZero

/-! Offset zero recovers exactly the sparse vector of the original coefficient buffer. Coordinates outside the lattice are compared separately. -/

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

theorem shift_at_degree (q F W A d u k : PTm n) (hw : Γ ⊢[PRAAx] le one W)
    (hl : Γ ⊢[PRAAx] lt (W*k) F) (hu : Γ ⊢[PRAAx] le u k) :
    Γ ⊢[PRAAx] entry (shiftSum q F W A d u) (W*k) ≐
      rem (integerLift q (exponentCoefficient A d (monus k u))) q := by
  have eq := congrMul (.eqRefl W) (eq_add_of_le hu)
  exact (entry_congr (.eqRefl _) eq).eqTrans
    (shift_read q F W A d u _ hw (lt_congr eq (.eqRefl _) hl))

theorem shift_origin (q F W A d : PTm n) (hw : Γ ⊢[PRAAx] le one W) :
    Γ ⊢[PRAAx] shiftSum q F W A d zero ≐ polynomialVector q F W A d := by
  refine packed_vectors_eq_of_entries F _ _ ⟨_,_,rfl⟩ ⟨_,_,rfl⟩ ?_
  ipra_enter [hl] with [hw] using [subst_shiftSum,subst_polynomialVector]
  ipra_scope l sh Δ shifting [q,F,W,A,d]
  refine .eqTrans ?_ (polynomial_vector_at _ _ _ _ _ _ hl).eqSymm
  unfold spacedCoefficient
  ipra_cases (eq_or_ne (rem l W') zero) as [hit,miss] with [hw,hl]
  · have eq := (div_mod_at (x := l) (Common.pos_of_one_le hw)).andE₁.eqTrans
      ((congrAdd (.eqRefl _) hit).eqTrans (add_zero _))
    have e := eq.eqTrans (congrMul (.eqRefl W') (zero_add _).eqSymm)
    exact (entry_congr (.eqRefl _) e).eqTrans ((shift_read q' F' W' A' d' zero _ hw
      (lt_congr e (.eqRefl _) hl)).eqTrans
        ((congrMul (eqb_of_eq hit) (.eqRefl _)).eqTrans (one_mul _)).eqSymm)
  · exact (shift_gap _ _ _ _ _ _ _ hw hl miss).eqTrans
      (mul_eq_zero_of_left (eqb_of_ne miss)).eqSymm

#print axioms shift_at_degree
#print axioms shift_origin

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
