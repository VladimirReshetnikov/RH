import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSlotEvaluationValue

/-! The constant monomial is the unit even when there are no variables. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.SlotEvaluation

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open HeckeColengthResidueAlgebra (product_congr product_fold_zero product_fold_succ product_fold_congr_bounded)
open Primes (prime)
open Fermat (subst_prime)
open LiftSubst (monomial subst_monomial monomial_zero monomial_succ factor factor_at params subst_params)
open TerminalFillingTraceLabelCounts (degreeCounts subst_degreeCounts)
open private degree_counts_at from
  IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Filling.TerminalFillingTraceLabelCounts
open TerminalFillingKronecker (substitutedExponent totalDegree digit_of_exponent_sum labelRange subst_labelRange)
open GaussianRationalLowCoefficientConvolution (exponentCoefficient subst_exponentCoefficient exponent_inside exponent_outside)
open HeckeColengthResidueSums (weightedVector subst_weightedVector weighted_vector_at coordinateBody coordinate_body_at weightedCoordinate)
open HeckeColengthResidueAlgebra (packed_vectors_eq_of_entries)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem empty (p F S H X b N : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le one F) :
    Γ ⊢[PRAAx] term p F S H X b N zero ≐ unit (liftPacket p F S H) := by
  suffices aux : ∀ r, (Γ ⊢[PRAAx] le r N) →
      (Γ ⊢[PRAAx] LiftSubst.monomial p F S H X (degreeCounts b zero N) r ≐ unit (liftPacket p F S H)) from
    aux N (le_refl _)
  intro r hr
  ipra_induct_upto r using [subst_monomial,subst_degreeCounts,subst_unit,subst_liftPacket]
  · exact LiftSubst.monomial_zero _ _ _ _ _ _
  · ipra_step [ih,hi] with [hp,hF,hr] using [subst_monomial,subst_degreeCounts,subst_unit,subst_liftPacket,subst_prime]
    ipra_scope i sh Δ shifting [p,F,S,H,X,b,N]
    have z := (degree_counts_at b' zero N' i (lt_of_lt_of_le hi hr)).eqTrans
      ((congrAp2 remF (quo_zero _) (.eqRefl _)).eqTrans (rem_zero _))
    refine (monomial_succ _ _ _ _ _ _ i).eqTrans (Prf.eqTrans ?_ (unit_square _ _ _ _ hp hF))
    refine product_congr _ _ _ ih ?_
    ipra_rw [z] using [subst_liftPower]
    exact product_fold_zero (var 1) _ _ _ _ _

#print axioms empty

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.SlotEvaluation
