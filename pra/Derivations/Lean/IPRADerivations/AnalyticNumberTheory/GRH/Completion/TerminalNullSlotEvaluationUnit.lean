import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSlotEvaluationWidth
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSlotEvaluationEmpty

/-! Evaluate the constant polynomial at lifted vectors. -/

set_option autoImplicit false
set_option maxHeartbeats 380000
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
open GaussianRationalMonicReduction (singleton singleton_lookup subst_singleton)
open GaussianRationalSyntheticDivision (qone subst_qone)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem unit_at (p F S H X b N l : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le one F)
    (hl : Γ ⊢[PRAAx] lt l F) :
    Γ ⊢[PRAAx] entry (value p F S H X b N (GaussianRationalMonicReduction.singleton qone) zero) l ≐
      entry (unit (liftPacket p F S H)) l := by
  refine (weighted_vector_at weight vector (pw p (succ H)) F one (data p F S H X b N (GaussianRationalMonicReduction.singleton qone) zero) l hl).eqTrans ?_
  refine Prf.eqTrans ?_ (ReplaySource.scale_entry _ _ _ _ _ _ (ReplaySource.scale_unit p F S H hp) hl).eqSymm
  refine congrAp2 remF ((sum_singleton _ _).eqTrans ((coord p F S H X b N (GaussianRationalMonicReduction.singleton qone) zero zero l).eqTrans ?_)) (.eqRefl _)
  refine congrMul ?_ (entry_congr (empty _ _ _ _ _ _ _ hp hF) (.eqRefl _))
  have e := (exponent_inside (GaussianRationalMonicReduction.singleton qone) zero zero (le_refl (Γ := Γ) zero)).eqTrans
    ((entry_congr (.eqRefl _) (monus_self _)).eqTrans (singleton_lookup qone))
  ipra_rw [e] using [subst_integerLift]
  exact integer_lift_one _

theorem unit_value (p F S H X b N : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le one F) :
    Γ ⊢[PRAAx] value p F S H X b N (GaussianRationalMonicReduction.singleton qone) zero ≐ unit (liftPacket p F S H) := by
  refine value_eq p F S H X b N (GaussianRationalMonicReduction.singleton qone) zero (HeckeColengthPackedMinor.width (liftPacket p F S H)) _ ⟨_,_,rfl⟩ (lift_fields p F S H).andE₂ ?_
  ipra_enter [hl] with [hp,hF] using [subst_value,GaussianRationalMonicReduction.subst_singleton,subst_qone,subst_unit,subst_liftPacket,subst_prime]
  exact unit_at _ _ _ _ _ _ _ _ hp hF hl

#print axioms unit_at
#print axioms unit_value

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.SlotEvaluation
