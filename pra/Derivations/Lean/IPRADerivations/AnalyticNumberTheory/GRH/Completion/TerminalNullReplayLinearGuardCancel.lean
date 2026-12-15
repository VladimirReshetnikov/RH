import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullReplayLinearGuardResidue
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullAccuracyEstimate

/-! Cancel a positive multiplier, spending precisely its prime valuation. -/

set_option autoImplicit false
set_option maxHeartbeats 940000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.ReplayLinear

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open HeckeColengthResidueSums (weightedVector subst_weightedVector weighted_vector_at)
open HeckeColengthResidueAlgebra (packed_vectors_eq_of_entries)
open Primes (prime)
open VectorJet (rowVector factors fixedRow)
open HeckeColengthResidueSums (coordinate_body_at scalarVector scalar_vector_at subst_scalarVector)
open Valuation (val)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem cancel_coordinate (p k K D F X l : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hD : Γ ⊢[PRAAx] le one D)
    (e : Γ ⊢[PRAAx] K ≐ k + val p D) (hl : Γ ⊢[PRAAx] lt l F)
    (z : Γ ⊢[PRAAx] scalarVector (pw p K) F D X ≐ sequence zero F zero) :
    Γ ⊢[PRAAx] rem (entry X l) (pw p k) ≐ zero := by
  refine lose_denominator _ _ _ _ _ hp hD (le_refl _) ?_
  refine (congrAp2 remF (.eqRefl _) (congrAp2 powF e.eqSymm (.eqRefl _))).eqTrans ?_
  refine (scalar_vector_at _ _ _ _ _ hl).eqSymm.eqTrans ((entry_congr z (.eqRefl _)).eqTrans ?_)
  refine (sequence_decode zero hl).eqTrans ?_
  simp only [inst2,PTm.subst_zero]
  exact .eqRefl _

theorem cancel_row {Δ : List (Fm PTm 1)} (p F k K J i D : PTm 1) (T : PTm 2) (B : PTm 3)
    (hp : Δ ⊢[PRAAx] prime p) (hD : Δ ⊢[PRAAx] le one D)
    (e : Δ ⊢[PRAAx] K ≐ k + val p D)
    (z : Δ ⊢[PRAAx] scalarVector (pw p K) F D (rowVector p K F T B J i) ≐ sequence zero F zero) :
    Δ ⊢[PRAAx] rowVector p k F T B J i ≐ sequence zero F zero := by
  have hk := le_congr (.eqRefl _) e.eqSymm (le_add_right _ _)
  refine packed_vectors_eq_of_entries F _ _ ⟨_,_,rfl⟩ ⟨_,_,rfl⟩ ?_
  unfold rowVector at z ⊢
  ipra_enter [hl] with [hp,hD,e,z,hk] using [subst_weightedVector,subst_scalarVector,subst_sequence,
    Fermat.subst_prime,FactorVector.subst_val]
  have h := factors_coordinate T (fixedRow B i) p k K J (var 1) (Syn.shift F) (var 0)
    (Γ := lt (var 0) (Syn.shift F) :: Δ.map Fm.shift)
    (by rw [MinorLift.substitute_slot]; exact hp)
    (by rw [MinorLift.substitute_slot,MinorLift.substitute_slot]; exact hk) hl
  simp only [MinorLift.substitute_slot,Syn.shift,pw] at h
  refine h.eqSymm.eqTrans ((cancel_coordinate _ _ _ _ _ _ _ hp hD e hl z).eqTrans ?_)
  refine Prf.eqTrans ?_ (sequence_decode zero hl).eqSymm
  simp only [inst2,PTm.subst_zero]
  exact .eqRefl _

#print axioms cancel_coordinate
#print axioms cancel_row

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.ReplayLinear
