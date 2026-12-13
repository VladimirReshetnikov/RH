import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullLiftDualPaidFactor

/-! A uniform iPRA criterion for a scaled transpose column to vanish
at the original precision. No separate termwise denominators are needed. -/

set_option autoImplicit false
set_option maxHeartbeats 1150000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftDual

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (sequence subst_sequence sequence_decode)
open HeckeColengthResidueAlgebra (packed_vectors_eq_of_entries)
open HeckeColengthResidueSums (scalarVector subst_scalarVector)
open Primes (prime)
open RationalArithmetic (multiply subst_multiply)
open GaussianRationalSyntheticBounds (natCode subst_natCode)
open RationalDeterminantPrimeIntegral (integral subst_integral)
open ReplayLinear (dualColumn commonOrder)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def allPaid (p F d U i J c : PTm 1) (G : PTm 2) (B : PTm 3) (x : PTm n) :=
  Fm.all (lt (var 0) (inst1 F (Syn.shift x)) ⟶
    integral (inst1 p (Syn.shift x)) (multiply (natCode (inst1 c (Syn.shift x)))
      (pairing d U i G B (inst1 J (Syn.shift x)) (Syn.shift x) (var 0))))
ipra_subst allPaid [subst_inst1,subst_integral,subst_multiply,subst_natCode,subst_pairing,
  Syn.subst_shift,Syn.shift_subst]

theorem paid_zero_of_order (p K F d U i J c : PTm 1) (G : PTm 2) (B : PTm 3) (x : PTm n)
    (hp : Γ ⊢[PRAAx] prime (inst1 p x))
    (order : Γ ⊢[PRAAx] Valuation.val (inst1 p x) (scaleAt d U J G x) ≐ inst1 K x)
    (h : Γ ⊢[PRAAx] allPaid p F d U i J c G B x) :
    Γ ⊢[PRAAx] scalarVector (pw (inst1 p x) (inst1 K x)) (inst1 F x) (inst1 c x)
      (columnAt p K F d U i J G B x) ≐ sequence zero (inst1 F x) zero := by
  refine packed_vectors_eq_of_entries (inst1 F x) _ _ ⟨_,_,rfl⟩ ⟨_,_,rfl⟩ ?_
  ipra_enter [hl] with [hp,order] using [subst_scalarVector,subst_columnAt,subst_sequence,
    subst_inst1,subst_scaleAt,FactorVector.subst_val,Fermat.subst_prime]
  refine (paid_column_zero_at p K F d U i J G B _ _ _ hp hl order (h.allOpen.wk.impE hl)).eqTrans ?_
  refine Prf.eqTrans ?_ (sequence_decode zero hl).eqSymm
  simp only [inst2,PTm.subst_zero]
  exact .eqRefl _

theorem paid_column_zero_prf {Δ : List (Fm PTm 1)} (p F d U i J c : PTm 1) (G : PTm 2) (B : PTm 3)
    (hp : Δ ⊢[PRAAx] prime p) (h : Δ ⊢[PRAAx] allPaid p F d U i J c G B (var 0)) :
    let T := jetFunctional d U G
    let K := commonOrder p d J T
    Δ ⊢[PRAAx] scalarVector (pw p K) F c (dualColumn p K F d U i J T B) ≐ sequence zero F zero := by
  intro T K
  have a := paid_zero_of_order p K F d U i J c G B (var 0)
    (by rw [slot_inst]; exact hp)
    (by simp only [scaleAt,slot_inst]; exact ReplayLinear.common_scale_order p d J T hp) h
  simp only [columnAt,slot_inst] at a
  exact a

#print axioms paid_zero_of_order
#print axioms paid_column_zero_prf

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftDual
