import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullLiftDualIntegralPair

/-! Each projected rational summand has the residue prescribed by the masked transpose. -/

set_option autoImplicit false
set_option maxHeartbeats 1190000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftDual

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open HeckeColengthResidueSums (weightedVector subst_weightedVector weighted_vector_at)
open HeckeColengthResidueAlgebra (packed_vectors_eq_of_entries)
open Primes (prime)
open MinorSubst (degreeWord subst_degreeWord)
open VectorJet (fixedColumn fixed_column_at common subst_common common_clears cleared_agreement
  factors_at nat_integral multiply_natural vector_contraction)
open RationalArithmetic (multiply subst_multiply)
open RationalAlgebra (multiply_associative multiply_congr)
open GaussianRationalSyntheticBounds (natCode natCode_multiply natCode_congr subst_natCode)
open Products (fact)
open ReplayLinear (mask code dualWeight dual_weight_at dualColumn commonOrder)
open RationalDeterminantPrimeIntegral (integral subst_integral)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem pairing_agrees_at (p K d U i J : PTm 1) (G : PTm 2) (B : PTm 3) (j x l : PTm n)
    (hp : Γ ⊢[PRAAx] prime (inst1 p x)) (hj : Γ ⊢[PRAAx] lt j (inst1 J x)) :
    let T := jetFunctional d U G
    let D := common T (inst1 J x) x * fact (inst1 d x)
    Γ ⊢[PRAAx] agreesAt (inst1 p x) (inst1 K x)
      (multiply (natCode D) (inst2 (pairingBody d U i G B) j (pairT x l)))
      (natCode (inst2 (dualWeight T p K d U J) j x * entry (inst2 (fixedColumn B i) j x) l)) := by
  intro T D
  rw [fixed_column_at]
  refine agree_congr (multiply_congr (.eqRefl _) (pairing_body_at _ _ _ _ _ _ _ _).eqSymm) (.eqRefl _) ?_
  ipra_cases (ReplayLinear.weight_split (inst1 d x) (inst1 U x) j) as [hit,miss] with [hp,hj]
  · refine agree_congr (multiply_congr (.eqRefl _) (multiply_congr (.eqRefl _)
      (natCode_congr (projected_word _ _ _ _ hit.andE₁).eqSymm))) (.eqRefl _) ?_
    exact agree_congr (multiply_associative _ _ _) (.eqRefl _)
      (multiply_natural _ hp (weight_at p K d U J G j x hp hj hit.andE₁))
  · rw [dual_weight_at]
    refine agree_congr ?_ (natCode_congr (mul_eq_zero_of_left
      (mul_eq_zero_of_left miss.andE₂)).eqSymm) (agree_self _ _ (natCode zero) hp)
    refine Prf.eqSymm ?_
    refine (multiply_congr (.eqRefl _) (multiply_congr (.eqRefl _)
      (natCode_congr (projected_other _ _ _ _ miss.andE₁)))).eqTrans ?_
    exact (multiply_congr (.eqRefl _) (TerminalJetExponential.multiply_zero_right _)).eqTrans
      (TerminalJetExponential.multiply_zero_right _)

#print axioms pairing_agrees_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftDual
