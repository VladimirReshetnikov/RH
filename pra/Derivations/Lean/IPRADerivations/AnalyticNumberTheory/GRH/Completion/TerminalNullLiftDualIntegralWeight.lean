import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullReplayLinearGuardValue

/-! The masked weight computation under arbitrary additional binders. -/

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

theorem factorial_weight_at (d U : PTm 1) (G : PTm 2) (D j x : PTm n)
    (h : Γ ⊢[PRAAx] degreeWord (inst1 d x) (inst1 U x) j (inst1 d x)) :
    Γ ⊢[PRAAx] multiply (natCode (mask (inst1 d x) (inst1 U x) j))
      (multiply (natCode D) (inst2 (jetFunctional d U G) j x)) ≐
      multiply (natCode (D * fact (inst1 d x))) (inst2 G j x) := by
  unfold jetFunctional
  rw [TerminalJetChain.source_at,TerminalJetDivisibility.exponents_at]
  have e : Γ ⊢[PRAAx] code (inst1 d x) (inst1 U x) j ≐ pairT j (inst1 d x) :=
    congrPairT h.andE₁ h.andE₂
  have m := (congrMul (eqb_of_eq e) (.eqRefl (ReplayLinear.multiplicity
    (inst1 d x) (inst1 U x) j))).eqTrans (one_mul _)
  refine (multiply_congr (natCode_congr m) (.eqRefl _)).eqTrans ?_
  refine (ReplayLinear.rescale _ _ _ _).eqTrans
    (multiply_congr (natCode_congr (congrMul (.eqRefl _) ?_)) (.eqRefl _))
  exact (multinomial_exact _ _).andE₂.eqSymm.eqTrans (congrAp2 factF h.andE₂ (.eqRefl _))

theorem weight_at (p K d U J : PTm 1) (G : PTm 2) (j x : PTm n)
    (hp : Γ ⊢[PRAAx] prime (inst1 p x)) (hj : Γ ⊢[PRAAx] lt j (inst1 J x))
    (h : Γ ⊢[PRAAx] degreeWord (inst1 d x) (inst1 U x) j (inst1 d x)) :
    let T := jetFunctional d U G
    let D := common T (inst1 J x) x
    Γ ⊢[PRAAx] agreesAt (inst1 p x) (inst1 K x)
      (multiply (natCode (D * fact (inst1 d x))) (inst2 G j x))
      (natCode (inst2 (dualWeight T p K d U J) j x)) := by
  intro T D
  rw [dual_weight_at,factors_at]
  have e := cleared_agreement _ (inst1 K x) D (inst2 T j x) hp (common_clears T _ x j hj)
  exact agree_congr (factorial_weight_at d U G D j x h) (natCode_multiply _ _)
    (agree_integral_factor hp (nat_integral _ _ hp) e)

#print axioms factorial_weight_at
#print axioms weight_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftDual
