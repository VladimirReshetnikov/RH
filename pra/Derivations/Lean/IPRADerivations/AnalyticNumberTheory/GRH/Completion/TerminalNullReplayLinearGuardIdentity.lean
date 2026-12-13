import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullReplayLinearGuardSum

/-! The scaled row equals the corresponding column of a transposed kernel after masking. -/

set_option autoImplicit false
set_option maxHeartbeats 1350000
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
open LeanProofs.ConciseIPRA
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open TerminalModelGuard (theory maximal)
open TerminalModelNumerals (Generated)
open TerminalModelInstances (all_iff)
open TerminalContext (Uses close)
open TerminalRateAccount (prepend item)
open TerminalFillingTraceLabelCounts (traceHeightSum)
open TerminalJetDivisibility (coefficient)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem dual_identity {Δ : List (Fm PTm 1)} (p F S P R d U N i K J : PTm 1)
    (T : PTm 2) (C : PTm 3) (hp : Δ ⊢[PRAAx] prime p)
    (hk : Δ ⊢[PRAAx] le K (succ P))
    (degree : Δ ⊢[PRAAx] totalDegree (degreeCounts (succ d) i N) N ≐ d)
    (eq : Δ ⊢[PRAAx] axis p F S P R d U N i J C (var 0)) :
    Δ ⊢[PRAAx] dualColumn p K F d U i J T C ≐
      scalarVector (pw p K) F (multiplicity d N i)
        (rowVector p K F T (LiftSubst.matrix p F S P R d U N) J i) := by
  refine packed_vectors_eq_of_entries F _ _ ⟨_,_,rfl⟩ ⟨_,_,rfl⟩ ?_
  unfold dualColumn rowVector
  ipra_enter [hl] with [hp,hk,degree,eq] using [Fermat.subst_prime,subst_axis,subst_weightedVector,
    subst_scalarVector,subst_multiplicity,totalDegree,subst_degreeCounts]
  have h := dual_coordinate p F S P R d U N i K J T C (var 1) (var 0)
    (Γ := lt (var 0) (Syn.shift F) :: Δ.map Fm.shift)
    (by rw [MinorLift.substitute_slot]; exact hp)
    (by simp only [MinorLift.substitute_slot]; exact hk)
    (by rw [MinorLift.substitute_slot]; exact hl)
    (by simp only [MinorLift.substitute_slot]; exact degree) eq
  simpa only [MinorLift.substitute_slot,Syn.shift,pw,subst_ap2] using h

theorem axis_of_entries {M : PRAModel} {v : M.V} (g : Generated M v)
    (p F S P R d U N i J : PTm 1) (C : PTm 3)
    (h : ∀ j : PTm 1, lt j J ∈ theory M v → degreeWord d U j d ∈ theory M v →
      let q := pw p (succ P)
      let B := LiftSubst.coeff q F (LiftSubst.expanded p F S P R d U N i) j
      (scalarVector q F (multiplicity d N i) B ≐
        scalarVector q F (multiplicity d U j) (inst3 C j i (var 0))) ∈ theory M v) :
    axis p F S P R d U N i J C (var 0) ∈ theory M v := by
  unfold axis
  rw [all_iff g]
  simp only [Fm.subst_imp,subst_duality,subst_inst1,subst_lt,Syn.subst_inst_shift,
    Syn.subst_var,Syn.inst_zero,slot_inst]
  exact h

#print axioms dual_identity
#print axioms axis_of_entries

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.ReplayLinear
