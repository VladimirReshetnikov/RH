import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullLiftDualIntegralSum

/-! An iPRA integrality criterion at the common precision of the cleared column. -/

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

def allIntegral (p F d U i J : PTm 1) (G : PTm 2) (B : PTm 3) (x : PTm n) :=
  Fm.all (lt (var 0) (inst1 F (Syn.shift x)) ⟶
    integral (inst1 p (Syn.shift x)) (pairing d U i G B (inst1 J (Syn.shift x)) (Syn.shift x) (var 0)))
ipra_subst allIntegral [subst_inst1,subst_integral,subst_pairing,Syn.subst_shift,Syn.shift_subst]

theorem zero_of_order (p K F d U i J : PTm 1) (G : PTm 2) (B : PTm 3) (x : PTm n)
    (hp : Γ ⊢[PRAAx] prime (inst1 p x))
    (order : Γ ⊢[PRAAx] Valuation.val (inst1 p x) (scaleAt d U J G x) ≐ inst1 K x)
    (h : Γ ⊢[PRAAx] allIntegral p F d U i J G B x) :
    Γ ⊢[PRAAx] columnAt p K F d U i J G B x ≐ sequence zero (inst1 F x) zero := by
  refine packed_vectors_eq_of_entries (inst1 F x) _ _ ⟨_,_,rfl⟩ ⟨_,_,rfl⟩ ?_
  ipra_enter [hl] with [hp,order] using [subst_columnAt,subst_sequence,subst_inst1,
    subst_scaleAt,FactorVector.subst_val,Fermat.subst_prime]
  refine (column_zero_at p K F d U i J G B _ _ hp hl order (h.allOpen.wk.impE hl)).eqTrans ?_
  refine Prf.eqTrans ?_ (sequence_decode zero hl).eqSymm
  simp only [inst2,PTm.subst_zero]
  exact .eqRefl _

theorem dual_column_zero_prf {Δ : List (Fm PTm 1)} (p F d U i J : PTm 1) (G : PTm 2) (B : PTm 3)
    (hp : Δ ⊢[PRAAx] prime p) (h : Δ ⊢[PRAAx] allIntegral p F d U i J G B (var 0)) :
    let T := jetFunctional d U G
    Δ ⊢[PRAAx] dualColumn p (commonOrder p d J T) F d U i J T B ≐ sequence zero F zero := by
  intro T
  have a := zero_of_order p (commonOrder p d J T) F d U i J G B (var 0)
    (by rw [slot_inst]; exact hp)
    (by simp only [scaleAt,slot_inst]; exact ReplayLinear.common_scale_order p d J T hp) h
  simp only [columnAt,slot_inst] at a
  exact a

#print axioms zero_of_order
#print axioms dual_column_zero_prf

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftDual
