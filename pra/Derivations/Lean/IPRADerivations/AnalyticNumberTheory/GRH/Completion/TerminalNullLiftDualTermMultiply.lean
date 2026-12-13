import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullLiftDualTermData

/-! Multiplying a coefficient vector distributes over the sparse terms selected for it. -/

set_option autoImplicit false
set_option maxHeartbeats 670000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftDual

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open HeckeColengthResidueSums (weightedVector subst_weightedVector weighted_vector_at
  weightedCoordinate coordinateBody coordinate_body_at)
open HeckeColengthResidueAlgebra (product_congr packed_vectors_eq_of_entries)
open TerminalJetResidueProducts (rem_sum_factor)
open Primes (prime)
open MinorSubst (degreeWord subst_degreeWord)
open LiftSubst

variable {n : ℕ} {Γ : List (Fm PTm n)}

def mixedSelector : PTm 2 := eqb
  (exponent (sndT (sndT (fstT (var 1)))) (var 0)) (sndT (var 1))

theorem mixed_selector_at (p F S H V P b t : PTm n) :
    Γ ⊢[PRAAx] inst2 mixedSelector t (mulData p F S H V P b) ≐ eqb (exponent P t) b := by
  ipra_eval [mulData,params,mixedSelector,subst_eqb,subst_exponent]

theorem mul_coeff (p F S H V P b : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hF : Γ ⊢[PRAAx] le one F) :
    Γ ⊢[PRAAx] liftMul p F S H V (coeff (pw p (succ H)) F P b) ≐
      weightedVector mixedSelector mixedBody (pw p (succ H)) F (count P) (mulData p F S H V P b) := by
  refine lift_weighted selector vectors _ _ p F S H V _ (pairT P b) _ hp hF ?_
  ipra_enter [_ht] using [subst_mulData]
  refine .andI ((selector_at _ _ _).eqTrans (mixed_selector_at _ _ _ _ _ _ _ _).eqSymm) ?_
  exact (product_congr _ _ _ (.eqRefl _) (vector_at _ _ _)).eqTrans
    (mixed_at _ _ _ _ _ _ _ _).eqSymm

theorem mixed_coordinate (p F S H V P b t l : PTm n) :
    Γ ⊢[PRAAx] inst2 (coordinateBody mixedSelector mixedBody) t
        (pairT (mulData p F S H V P b) l) ≐
      eqb (exponent P t) b * entry (liftMul p F S H V (vector P t)) l :=
  (coordinate_body_at _ _ _ _ _).eqTrans (congrMul (mixed_selector_at _ _ _ _ _ _ _ _)
    (entry_congr (mixed_at _ _ _ _ _ _ _ _) (.eqRefl _)))

#print axioms mixed_selector_at
#print axioms mul_coeff
#print axioms mixed_coordinate

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftDual
