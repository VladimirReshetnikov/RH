import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingBoundSource
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingContractionRecovery
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingOutputPrecision
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingSourceIdentity
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorLiftBandProof

/-! A source identity at every assignment supplies the projected column congruence after the actual transpose substitution. -/

set_option autoImplicit false
set_option maxHeartbeats 2450000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open Primes (prime)
open TerminalFillingTraceLabelCounts (degreeCounts subst_degreeCounts)
open TerminalFillingKronecker (totalDegree)
open Fermat (subst_prime)
open LiftDual (projected subst_projected)
open HeckeColengthResidueSums (weightedVector subst_weightedVector weighted_vector_at
  coordinateBody coordinate_body_at)
open ReplayLinear (extend transposeInput tariffsAt)
open MinorSubst (volume subst_volume)
open TerminalFillingKronecker (labelRange)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem matches_of_evaluates {Δ : List (Fm PTm 1)} (a : FamilyNetwork 1) (s : SourceTerms)
    (H b d J W i l : PTm 1)
    (hp : Δ ⊢[PRAAx] prime a.p) (perm : Δ ⊢[PRAAx] a.permutation)
    (hl : Δ ⊢[PRAAx] lt l a.degree) (hi : Δ ⊢[PRAAx] lt i W)
    (room : Δ ⊢[PRAAx] lt (outputBound a.Q b d) W)
    (high : Δ ⊢[PRAAx] le (VectorGrid.depth d W zero) (succ H))
    (ok : Δ ⊢[PRAAx] s.admissible a b d) (ev : Δ ⊢[PRAAx] s.evaluates a H b d J) :
    let U := volume a.Q b a.m
    let M := transposeInput a H (tariffsAt a b) b
    let B := matrix a.p a.degree a.S H M d (slotCount a.Q b) U
    Δ ⊢[PRAAx] s.matchesColumn a H b d J i l B := by
  intro U M B
  ipra_enter [ht] with [hp,perm,hl,hi,room,high] using
    [subst_prime,FamilyNetwork.permutation,subst_routes,subst_network_degree,subst_outputBound,
     VectorGrid.subst_depth]
  let v := ReplayLinear.extend a
  have valid := ok.allOpen.wk.impE ht
  have budget := valid.andE₂.andE₂
  have hd := le_trans (le_add_right _ _) budget.andE₁
  have hP := source_product_bound v (Syn.shift H) (Syn.shift b) (Syn.shift d)
    s.edges s.powers s.length s.prefactor hp budget.andE₁ budget.andE₂
  have e := ev.allOpen.wk.impE ht
  have recov := recover_contraction (Γ := lt (var 0) (Syn.shift s.size) :: Δ.map Fm.shift)
    a.p a.degree a.S H M d (slotCount a.Q b) U i s.coefficients (Syn.shift J) (Syn.shift W)
    (var 1 : PTm 2) (var 0) (Syn.shift l) (sourceProduct v (Syn.shift H) (Syn.shift b)
      (Syn.shift d) s.edges s.powers s.length s.prefactor)
  unfold M U at recov
  simp only [MinorLift.substitute_slot,Syn.shift,subst_network_degree,subst_transpose,
    subst_slotCount,subst_volume] at recov
  refine recov hp hl room hP hi high ?_
  intro z
  exact (s.read_input a H b d J _ e).eqTrans (eval_source_product v (Syn.shift H) (Syn.shift b)
    (Syn.shift d) s.edges s.powers s.length s.prefactor z hp perm valid.andE₁ hd).eqSymm

#print axioms matches_of_evaluates

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst
