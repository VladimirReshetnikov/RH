import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCoordinatesLinear

/-! Multiply by the next factor and read a coordinate as a sum over
the basis vectors for that factor. -/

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

def stepData (p F S H A X : PTm n) :=
  pairT (pairT p F) (pairT (pairT S H) (pairT A X))
ipra_subst stepData

def stepWeight : PTm 2 := entry (sndT (sndT (sndT (var 1)))) (var 0)

def stepVector : PTm 2 :=
  let a := fstT (var 1)
  let b := fstT (sndT (var 1))
  liftMul (fstT a) (sndT a) (fstT b) (sndT b)
    (fstT (sndT (sndT (var 1)))) (coordinateVector (sndT a) (var 0))

def stepCoordinate := coordinateBody stepWeight stepVector

theorem step_weight_at (p F S H A X v : PTm n) :
    Γ ⊢[PRAAx] inst2 stepWeight v (stepData p F S H A X) ≐ entry X v := by
  ipra_eval [stepWeight,stepData,subst_entry]

theorem step_vector_at (p F S H A X v : PTm n) :
    Γ ⊢[PRAAx] inst2 stepVector v (stepData p F S H A X) ≐
      liftMul p F S H A (coordinateVector F v) := by
  ipra_eval [stepVector,stepData,subst_liftMul,subst_coordinateVector]

theorem step_coordinate_at (p F S H A X l v : PTm n) :
    Γ ⊢[PRAAx] inst2 stepCoordinate v (pairT (stepData p F S H A X) l) ≐
      entry X v * entry (liftMul p F S H A (coordinateVector F v)) l :=
  (coordinate_body_at _ _ _ _ _).eqTrans (congrMul (step_weight_at _ _ _ _ _ _ _)
    (entry_congr (step_vector_at _ _ _ _ _ _ _) (.eqRefl _)))

theorem step_coordinate_sum (p F S H A X l : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le one F) (hl : Γ ⊢[PRAAx] lt l F) :
    Γ ⊢[PRAAx] entry (liftMul p F S H A X) l ≐
      rem (ap2 (sumF stepCoordinate) F (pairT (stepData p F S H A X) l)) (pw p (succ H)) := by
  have e : Γ ⊢[PRAAx] liftMul p F S H A X ≐ weightedVector stepWeight stepVector
      (pw p (succ H)) F F (stepData p F S H A X) := by
    refine lift_coordinates _ _ _ _ _ _ _ _ _ hp hF ?_
    ipra_enter [_hv] using [subst_stepData]
    exact .andI (step_weight_at _ _ _ _ _ _ _).eqSymm (step_vector_at _ _ _ _ _ _ _).eqSymm
  exact (entry_congr e (.eqRefl _)).eqTrans (weighted_vector_at _ _ _ _ _ _ _ hl)

#print axioms step_weight_at
#print axioms step_vector_at
#print axioms step_coordinate_at
#print axioms step_coordinate_sum

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
