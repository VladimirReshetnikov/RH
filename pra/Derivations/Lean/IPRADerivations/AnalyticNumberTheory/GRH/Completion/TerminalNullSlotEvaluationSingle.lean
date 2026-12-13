import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSlotEvaluationValue
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Residue.HeckeColengthResidueUnitFold

/-! Read the monomial of one variable, allowing unreduced input vectors. -/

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
open HeckeColengthMonicUnitReading (power_digit)
open HeckeColengthResidueUnitFold (product_fold_single_factor)
open LeanProofs.IPRA.Foundations.GuardedTotalization (sel sel_zero sel_one)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem unital (p F S H X : PTm n) (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le one F) :
    let u := unit (liftPacket p F S H)
    Γ ⊢[PRAAx] liftMul p F S H u (liftMul p F S H u X) ≐ liftMul p F S H u X :=
  (assoc _ _ _ _ _ _ _ hp hF).eqSymm.eqTrans (product_congr _ _ _ (unit_square _ _ _ _ hp hF) (.eqRefl _))

theorem single (p F S H X b N a : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le one F)
    (hb : Γ ⊢[PRAAx] le two b) (ha : Γ ⊢[PRAAx] lt a N) :
    let u := unit (liftPacket p F S H)
    Γ ⊢[PRAAx] term p F S H X b N (pw b a) ≐ liftMul p F S H u (entry X a) := by
  intro u
  have step := unital p F S H (entry X a) hp hF
  refine product_fold_single_factor LiftSubst.factor _ _ _ u _ N a _ ha ?_ (unit_square _ _ _ _ hp hF)
    step ((lift_comm p F S H _ _ hp hF).eqTrans step)
  dsimp only [u]
  ipra_enter [hi] with [hb] using [subst_params,subst_degreeCounts,subst_unit,
    subst_liftPacket,subst_liftMul,subst_entry]
  ipra_scope i sh Δ shifting [p,F,S,H,X,b,N,a]
  refine (LiftSubst.factor_at p' F' S' H' X' _ i).eqTrans ?_
  have digit := (degree_counts_at b' (pw b' a') N' i hi).eqTrans (power_digit b' a' i hb)
  ipra_cases (eq_or_ne i a') as [eq,ne] with [digit]
  · ipra_rw [digit,sel_one (eqb_of_eq eq),eqb_of_eq eq,eq] using [subst_liftPower,subst_entry]
    exact (product_fold_succ (var 1) _ _ _ _ zero (entry X' a')).eqTrans
      (product_congr _ _ _ (product_fold_zero (var 1) _ _ _ _ _) (.eqRefl _))
  · ipra_rw [digit,sel_zero (eqb_of_ne ne),eqb_of_ne ne] using [subst_liftPower]
    exact product_fold_zero (var 1) _ _ _ _ _

#print axioms unital
#print axioms single

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.SlotEvaluation
