import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullLiftSubstAction

/-! Weighting the collected coefficients by powers evaluates the same sparse expansion. -/

set_option autoImplicit false
set_option maxHeartbeats 560000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.ReplayLinear

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open HeckeColengthResidueSums (weightedVector subst_weightedVector weighted_vector_at coordinateBody coordinate_body_at)
open HeckeColengthResidueAlgebra (product_congr packed_vectors_eq_of_entries)
open Primes (prime)
open LiftSubst (action subst_action eval subst_eval lookup_coordinate)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def sampleWeights (z : PTm 1) : PTm 2 := pw (inst1 z (var 1)) (var 0)

theorem sample_weights_at (z : PTm 1) (j x : PTm n) :
    inst2 (sampleWeights z) j x = pw (inst1 z x) j := by
  simp only [sampleWeights,inst2,pw,subst_ap2,subst_inst1,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]

theorem sample_action (z : PTm 1) (q F P x : PTm n) :
    Γ ⊢[PRAAx] action (sampleWeights z) q F P x ≐ eval q F P (inst1 z x) := by
  refine packed_vectors_eq_of_entries F _ _ ⟨_,_,rfl⟩ ⟨_,_,rfl⟩ ?_
  ipra_enter [hl] using [subst_action,subst_eval,subst_inst1]
  refine (weighted_vector_at _ _ _ _ _ _ _ hl).eqTrans
    (Prf.eqTrans ?_ (weighted_vector_at _ _ _ _ _ _ _ hl).eqSymm)
  refine congrAp2 remF (sum_congr_bounded _ _ _ _ _ ?_) (.eqRefl _)
  ipra_enter [_hi] using [subst_inst1]
  refine (lookup_coordinate (sampleWeights z) _ _ _ _).eqTrans
    (Prf.eqTrans ?_ (LiftSubst.coordinate_at _ _ _ _).eqSymm)
  rw [sample_weights_at]
  exact .eqRefl _

#print axioms sample_weights_at
#print axioms sample_action

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.ReplayLinear
