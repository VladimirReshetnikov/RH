import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSlotEvaluationValue

/-! Compare a weighted sum and a vector whose stored width agrees with the ambient width. -/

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
open LeanProofs.IPRA.Foundations.MasterCertificate (sequence subst_sequence)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem weighted_eq (w t u : PTm 2) (q F D N x y : PTm n) (dim : Γ ⊢[PRAAx] D ≐ F)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift F) ⟶
      entry (Syn.shift (weightedVector w t q F N x)) (var 0) ≐
        entry (Syn.shift (sequence u D y)) (var 0))) :
    Γ ⊢[PRAAx] weightedVector w t q F N x ≐ sequence u D y := by
  have e : Γ ⊢[PRAAx] sequence u D y ≐ sequence u F y := by ipra_rw [dim] using [subst_sequence]
  refine Prf.eqTrans ?_ e.eqSymm
  refine packed_vectors_eq_of_entries F _ _ ⟨_,_,rfl⟩ ⟨_,_,rfl⟩ ?_
  exact .allI (.impI ((h.allOpen.wk.impE Prf.hyp0).eqTrans (entry_congr e.shift.wk (.eqRefl _))))

#print axioms weighted_eq

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.SlotEvaluation
