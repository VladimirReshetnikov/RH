import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSlotEvaluationPacked

/-! Permit the original packet width when identifying values by their entries. -/

set_option autoImplicit false
set_option maxHeartbeats 300000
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
open LeanProofs.IPRA.Foundations.MasterCertificate (sequence)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem value_eq (p F S H X b N P d D Y : PTm n)
    (shape : ∃ (u : PTm 2) (x : PTm n), Y = sequence u D x) (dim : Γ ⊢[PRAAx] D ≐ F)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift F) ⟶
      entry (Syn.shift (value p F S H X b N P d)) (var 0) ≐ entry (Syn.shift Y) (var 0))) :
    Γ ⊢[PRAAx] value p F S H X b N P d ≐ Y := by
  obtain ⟨u,x,rfl⟩ := shape
  exact weighted_eq weight vector u (pw p (succ H)) F D (succ d) (data p F S H X b N P d) x dim h

theorem value_congr (p F S H X b N : PTm n) {P Q d e : PTm n}
    (h : Γ ⊢[PRAAx] P ≐ Q) (g : Γ ⊢[PRAAx] d ≐ e) :
    Γ ⊢[PRAAx] value p F S H X b N P d ≐ value p F S H X b N Q e := by
  ipra_rw [h,g] using [subst_value]

#print axioms value_eq
#print axioms value_congr

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.SlotEvaluation
