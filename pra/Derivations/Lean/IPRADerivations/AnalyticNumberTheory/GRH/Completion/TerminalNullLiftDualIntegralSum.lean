import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullLiftDualIntegralTerm
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullLiftDualIntegralDivisible

/-! The cleared transpose pairing vanishes coordinatewise when the rational pairing is integral. -/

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

def columnAt (p K F d U i J : PTm 1) (G : PTm 2) (B : PTm 3) (x : PTm n) :=
  weightedVector (dualWeight (jetFunctional d U G) p K d U J) (fixedColumn B i)
    (pw (inst1 p x) (inst1 K x)) (inst1 F x) (inst1 J x) x
ipra_subst columnAt [subst_weightedVector,subst_inst1]

def scaleAt (d U J : PTm 1) (G : PTm 2) (x : PTm n) :=
  common (jetFunctional d U G) (inst1 J x) x * fact (inst1 d x)
ipra_subst scaleAt [subst_common,subst_inst1,fact]

theorem pairing_agrees (p K F d U i J : PTm 1) (G : PTm 2) (B : PTm 3) (x l : PTm n)
    (hp : Γ ⊢[PRAAx] prime (inst1 p x)) (hl : Γ ⊢[PRAAx] lt l (inst1 F x)) :
    Γ ⊢[PRAAx] agreesAt (inst1 p x) (inst1 K x)
      (multiply (natCode (scaleAt d U J G x)) (pairing d U i G B (inst1 J x) x l))
      (natCode (entry (columnAt p K F d U i J G B x) l)) := by
  unfold columnAt pairing
  refine agree_congr (RationalSumLinearity.sum_homogeneous _ _ _ _) (.eqRefl _) ?_
  refine vector_contraction _ _ _ _ _ _ _ _ _ _ hp hl ?_
  ipra_enter [hj] with [hp] using [subst_pairT,subst_inst1,Fermat.subst_prime,subst_natCode,subst_scaleAt]
  exact agree_congr (RationalSumLinearity.scaled_term _ _ _ _).eqSymm (.eqRefl _)
    (pairing_agrees_at p K d U i J G B _ _ _ hp hj)

theorem column_zero_at (p K F d U i J : PTm 1) (G : PTm 2) (B : PTm 3) (x l : PTm n)
    (hp : Γ ⊢[PRAAx] prime (inst1 p x)) (hl : Γ ⊢[PRAAx] lt l (inst1 F x))
    (order : Γ ⊢[PRAAx] Valuation.val (inst1 p x) (scaleAt d U J G x) ≐ inst1 K x)
    (it : Γ ⊢[PRAAx] integral (inst1 p x) (pairing d U i G B (inst1 J x) x l)) :
    Γ ⊢[PRAAx] entry (columnAt p K F d U i J G B x) l ≐ zero := by
  have m := rem_of_integral _ _ _ _ _ hp order it (pairing_agrees p K F d U i J G B x l hp hl)
  have hq := Common.pos_pw (Common.pos_of_two_le hp.andE₁) (inst1 K x)
  have v := weighted_vector_at (dualWeight (jetFunctional d U G) p K d U J) (fixedColumn B i)
    (pw (inst1 p x) (inst1 K x)) _ (inst1 J x) x l hl
  exact v.eqTrans ((Division.rem_idempotent hq).eqSymm.eqTrans
    ((congrAp2 remF v.eqSymm (.eqRefl _)).eqTrans m))

#print axioms pairing_agrees
#print axioms column_zero_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftDual
