import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullReplayLinearGuardFactorial

/-! The source series is cleared by one common factor whose valuation is exactly the test precision. -/

set_option autoImplicit false
set_option maxHeartbeats 960000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.ReplayLinear

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open HeckeColengthResidueSums (weightedVector subst_weightedVector weighted_vector_at)
open HeckeColengthResidueAlgebra (packed_vectors_eq_of_entries)
open Primes (prime)
open TerminalFillingTraceLabelCounts (degreeCounts subst_degreeCounts)
open TerminalFillingKronecker (substitutedExponent totalDegree)
open MinorSubst (degreeWord subst_degreeWord)
open VectorJet (rowVector factors fixedRow fixed_row_at fixedColumn fixed_column_at)
open HeckeColengthResidueSums (scalarVector scalar_vector_at subst_scalarVector coordinateBody coordinate_body_at)
open TerminalJetResidueProducts (rem_sum_factor)
open RationalArithmetic (multiply)
open RationalAlgebra (multiply_associative multiply_congr)
open GaussianRationalSyntheticBounds (natCode natCode_multiply natCode_congr)
open Products (fact)
open VectorJet (common common_clears cleared_agreement factors_at nat_integral)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem dual_weight_value {Δ : List (Fm PTm 1)} (p K d U j J : PTm 1) (G : PTm 2)
    (hp : Δ ⊢[PRAAx] prime p) (hj : Δ ⊢[PRAAx] lt j J)
    (h : Δ ⊢[PRAAx] degreeWord d U j d) :
    let T := jetFunctional d U G
    let D := common T J (var 0)
    Δ ⊢[PRAAx] agreesAt p K (multiply (natCode (D * fact d)) (inst2 G j (var 0)))
      (natCode (inst2 (dualWeight T p K d U J) j (var 0))) := by
  intro T D
  rw [dual_weight_at,factors_at]
  simp only [slot_inst]
  have e := cleared_agreement p K D (inst2 T j (var 0)) hp (common_clears T J (var 0) j hj)
  exact agree_congr (factorial_weight D d U j G h) (natCode_multiply _ _)
    (agree_integral_factor hp (nat_integral p _ hp) e)

theorem common_scale_order {Δ : List (Fm PTm 1)} (p d J : PTm 1) (T : PTm 2)
    (hp : Δ ⊢[PRAAx] prime p) :
    Δ ⊢[PRAAx] Valuation.val p (common T J (var 0) * fact d) ≐ commonOrder p d J T := by
  have pos := Common.pos_of_one_le (VectorJet.common_positive (Γ := Δ) T J (var 0))
  have fac := Common.pos_of_one_le (LeanProofs.IPRA.Probability.SortingBound.fact_pos (Γ := Δ) d)
  exact (ValuationMul.val_mul hp pos fac).eqTrans (congrAdd (VectorJet.guard_order p T J hp) (.eqRefl _))

#print axioms dual_weight_value
#print axioms common_scale_order

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.ReplayLinear
