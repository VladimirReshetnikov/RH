import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullLiftDualBasic
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullLiftSubstHomogeneous
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullLiftSubstCoefficients

/-! The summands of the coefficient recurrence for multiplication by a linear form. -/

set_option autoImplicit false
set_option maxHeartbeats 1190000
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

def termData (p F S H P M d U i b : PTm n) :=
  pairT (params p F S H P M) (pairT (pairT d U) (pairT i b))
ipra_subst termData [subst_params]

def termWeight : PTm 2 :=
  let v := sndT (var 1)
  active (fstT (fstT v)) (sndT (fstT v)) (sndT (sndT v)) (var 0)

def termVector : PTm 2 :=
  let u := fstT (fstT (var 1))
  let v := sndT (fstT (var 1))
  let t := sndT (var 1)
  let p := fstT (fstT u)
  let F := sndT (fstT u)
  let H := sndT (sndT u)
  liftMul p F (fstT (sndT u)) H (cell (sndT v) (fstT (sndT t)) (var 0))
    (coeff (pw p (succ H)) F (fstT v) (lower (fstT (fstT t)) (sndT (sndT t)) (var 0)))

theorem term_weight_at (p F S H P M d U i b j : PTm n) :
    Γ ⊢[PRAAx] inst2 termWeight j (termData p F S H P M d U i b) ≐ active d U b j := by
  ipra_eval [termWeight,termData,subst_active]

theorem term_vector_at (p F S H P M d U i b j : PTm n) :
    Γ ⊢[PRAAx] inst2 termVector j (termData p F S H P M d U i b) ≐
      liftMul p F S H (cell M i j) (coeff (pw p (succ H)) F P (lower d b j)) := by
  ipra_eval [termVector,termData,params,subst_liftMul,subst_cell,subst_coeff,subst_lower]

#print axioms term_weight_at
#print axioms term_vector_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftDual
