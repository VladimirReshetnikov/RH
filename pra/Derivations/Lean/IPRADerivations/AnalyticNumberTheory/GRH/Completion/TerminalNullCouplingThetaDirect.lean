import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaCoefficient

/-! Reading a summand directly at an index gives its test bit times the contribution there. -/

set_option autoImplicit false
set_option maxHeartbeats 1560000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (subst_entry)
open LeanProofs.IPRA.Signum (sg)
open MinorSubst (volume subst_volume)

variable {Γ : List (Fm PTm 1)}

private theorem read_index (y j i : PTm 1) (Z : PTm 2) :
    Γ ⊢[PRAAx] inst2 (allIndices y Z) i (pairT j (var 0)) ≐
      sg (inst2 keepBody i y) * inst2 Z i (var 0) := by
  have pull (f : PTm 2) (x : PTm 1) :
      inst2 (inst2 f (var 0 : PTm 2) (sndT (var 1))) i x = inst2 f i (sndT x) := by
    change Syn.subst ![i,x] (inst2 f (var 0 : PTm 2) (sndT (var 1))) = _
    simp only [subst_inst2,subst_sndT,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  rw [allIndices,pull]
  refine (congrInst2 _ (.eqRefl _) (snd_pair _ _)).eqTrans ?_
  change Γ ⊢[PRAAx] Syn.subst ![i,var 0] (sg (inst2 keepBody (var 0) (Syn.shift y)) * Z) ≐ _
  simp only [PTm.subst_mul,sg,PTm.subst_monus,PTm.subst_succ,PTm.subst_zero,subst_inst2,
    sample_read_shift,Syn.subst_var,Matrix.cons_val_zero]
  exact .eqRefl _

theorem direct_at (a : FamilyNetwork 1) (b D d F R S X V W Λ j l i : PTm 1) :
    let U := volume a.Q b a.m
    let y := inputs a.p a.r d U a.edges
    let g := allIndices y (termBody a b D d F R S X V W Λ j l)
    Γ ⊢[PRAAx] inst2 g i (pairT j (var 0)) ≐
      sg (keep a.p a.r d U a.edges i) * term a b D d F R S X V W Λ j l i := by
  intro U y g
  refine (read_index y j i _).eqTrans (congrMul (Common.congrSg (body_at _ _ _ _ _ _)) ?_)
  simp only [termBody,term,contribution,inst2,ReplayLinear.extend,subst_expWeight,
    subst_localNumerator,subst_entry,PTm.subst_mul,subst_wordFrequency,subst_sourceWords,
    subst_factor,pw,subst_ap2,PTm.subst_add,subst_blocks,subst_edgeList,subst_powerList,
    subst_letter,subst_volume,mapNetwork,sample_read_shift,Syn.subst_var,Matrix.cons_val_zero]
  exact .eqRefl _

#print axioms direct_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
