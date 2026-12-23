import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQuerySupply

/-! # The selected twist keeps its exact residue at the packed query

The two divisibilities from the selection suffice for the inert
estimates. At the twist itself the early collision test uses the
candidate residue modulo 18480. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 10000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra
open NearRowsBlockGrid (lift liftInputs)
open OrdinaryInvolutionLogEulerRows (modulus residue)
open OrdinaryInvolutionQueryRule (Request)
open OrdinaryInvolutionQueryRule.Request (movingInputs queryPairedSource)
open PrincipalTaylorPrescribedAgreement (report_length_paid)
open SignedGammaWindowSelection.Grid (scalarAt)
open TwistChoiceSelection (candidate_guards)

theorem query_twist_residue (r : Request)
    (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) r.N) :
    ([] : List (Fm PTm 1)) ⊢[PRAAx] rem r.movingInputs.twist (num 18480) ≐ num 9239 := by
  have hT : ([] : List (Fm PTm 1)) ⊢[PRAAx] le one r.frame.T :=
    Common.one_le_mul _ _ (by ipra_pos) (le_trans (by ipra_pos) (report_length_paid _ hN))
  have accepted := (OrdinaryInvolutionSelection.select r.frame hT).andE₂.andE₁
  have chosen := (candidate_guards r.frame.d modulus residue r.frame.r.data accepted).andE₂.andE₁
  have packed := chosen.subst (fun _ : Fin 1 => (fstT (sndT (var 0)) : PTm 1))
  simp only [List.map_nil,Fm.subst_eq,rem,subst_ap2,modulus,residue,PTm.subst_num] at packed
  simp only [movingInputs,liftInputs,queryPairedSource,lift,RHContourQuery.lift,
    scalarAt,Syn.subst_subst,subst_fstT,Syn.subst_var]
  exact packed

#print axioms query_twist_residue

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
