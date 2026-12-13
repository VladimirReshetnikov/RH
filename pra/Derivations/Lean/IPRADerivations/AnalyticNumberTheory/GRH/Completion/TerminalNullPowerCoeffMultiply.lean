import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullLiftSubstCoefficients
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullLiftSubstMultiply

/-! Multiplication by a fixed vector distributes over a collected sparse coefficient. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open HeckeColengthResidueSums (weightedVector subst_weightedVector weighted_vector_at
  weightedCoordinate coordinateBody coordinate_body_at scalarVector subst_scalarVector scalar_vector_at)
open HeckeColengthResidueAlgebra (product_congr packed_vectors_eq_of_entries)
open Primes (prime)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def selectWeight : PTm 2 := eqb
  (exponent (sndT (sndT (fstT (var 1)))) (var 0)) (sndT (var 1))

theorem select_weight_at (p F S H V P j w : PTm n) :
    Γ ⊢[PRAAx] inst2 selectWeight w (mulData p F S H V P j) ≐ eqb (exponent P w) j := by
  ipra_eval [mulData,params,selectWeight,subst_eqb,subst_exponent]

theorem mul_coeff (p F S H V P j : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hF : Γ ⊢[PRAAx] le one F) :
    Γ ⊢[PRAAx] liftMul p F S H V (coeff (pw p (succ H)) F P j) ≐
      weightedVector selectWeight mixedBody (pw p (succ H)) F (count P) (mulData p F S H V P j) := by
  refine lift_weighted selector vectors _ _ p F S H V _ (pairT P j) _ hp hF ?_
  ipra_enter [_hw] using [subst_mulData]
  refine .andI ((selector_at _ _ _).eqTrans (select_weight_at _ _ _ _ _ _ _ _).eqSymm) ?_
  exact (product_congr _ _ _ (.eqRefl _) (vector_at _ _ _)).eqTrans
    (mixed_at _ _ _ _ _ _ _ _).eqSymm

theorem select_coordinate (p F S H V P j w l : PTm n) :
    Γ ⊢[PRAAx] inst2 (coordinateBody selectWeight mixedBody) w
        (pairT (mulData p F S H V P j) l) ≐
      eqb (exponent P w) j * entry (liftMul p F S H V (vector P w)) l :=
  (coordinate_body_at _ _ _ _ _).eqTrans (congrMul (select_weight_at _ _ _ _ _ _ _ _)
    (entry_congr (mixed_at _ _ _ _ _ _ _ _) (.eqRefl _)))

#print axioms select_weight_at
#print axioms mul_coeff
#print axioms select_coordinate

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst
