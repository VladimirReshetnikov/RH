import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaDistribute

/-! Pointwise operations on finite coefficient tables in the packed
monic quotient. Each table stores the first N coefficients. -/

set_option autoImplicit false
set_option maxHeartbeats 810000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open HeckeColengthResidueAdd (sumVector subst_sumVector)
open HeckeColengthResidueSums (scalarVector subst_scalarVector)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def jetAddData (q F A B : PTm n) := pairT (pairT q F) (pairT A B)
ipra_subst jetAddData

def jetAddBody : PTm 2 :=
  let a := fstT (var 1)
  let b := sndT (var 1)
  sumVector (fstT a) (sndT a) (entry (fstT b) (var 0)) (entry (sndT b) (var 0))

theorem jet_add_body (q F A B i : PTm n) :
    Γ ⊢[PRAAx] inst2 jetAddBody i (jetAddData q F A B) ≐ sumVector q F (entry A i) (entry B i) := by
  ipra_eval [jetAddBody,jetAddData,subst_sumVector,subst_entry]

def jetAdd (q F N A B : PTm n) := sequence jetAddBody N (jetAddData q F A B)
ipra_subst jetAdd [subst_sequence,subst_jetAddData]

theorem jet_add_at (q F N A B i : PTm n) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] entry (jetAdd q F N A B) i ≐ sumVector q F (entry A i) (entry B i) :=
  (sequence_decode jetAddBody hi).eqTrans (jet_add_body q F A B i)

def jetScaleData (q F a A : PTm n) := pairT (pairT q F) (pairT a A)
ipra_subst jetScaleData

def jetScaleBody : PTm 2 :=
  let u := fstT (var 1)
  let v := sndT (var 1)
  scalarVector (fstT u) (sndT u) (fstT v) (entry (sndT v) (var 0))

theorem jet_scale_body (q F a A i : PTm n) :
    Γ ⊢[PRAAx] inst2 jetScaleBody i (jetScaleData q F a A) ≐ scalarVector q F a (entry A i) := by
  ipra_eval [jetScaleBody,jetScaleData,subst_scalarVector,subst_entry]

def jetScale (q F N a A : PTm n) := sequence jetScaleBody N (jetScaleData q F a A)
ipra_subst jetScale [subst_sequence,subst_jetScaleData]

theorem jet_scale_at (q F N a A i : PTm n) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] entry (jetScale q F N a A) i ≐ scalarVector q F a (entry A i) :=
  (sequence_decode jetScaleBody hi).eqTrans (jet_scale_body q F a A i)

def jetActData (q F R S X A : PTm n) :=
  pairT (pairT (pairT q F) (pairT R S)) (pairT X A)
ipra_subst jetActData

def jetActBody : PTm 2 :=
  let a := fstT (fstT (var 1))
  let b := sndT (fstT (var 1))
  let c := sndT (var 1)
  monicMul (fstT a) (sndT a) (fstT b) (sndT b) (fstT c) (entry (sndT c) (var 0))

theorem jet_act_body (q F R S X A i : PTm n) :
    Γ ⊢[PRAAx] inst2 jetActBody i (jetActData q F R S X A) ≐ monicMul q F R S X (entry A i) := by
  ipra_eval [jetActBody,jetActData,subst_monicMul,subst_entry]

def jetAct (q F R S N X A : PTm n) :=
  sequence jetActBody N (jetActData q F R S X A)
ipra_subst jetAct [subst_sequence,subst_jetActData]

theorem jet_act_at (q F R S N X A i : PTm n) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] entry (jetAct q F R S N X A) i ≐ monicMul q F R S X (entry A i) :=
  (sequence_decode jetActBody hi).eqTrans (jet_act_body q F R S X A i)

#print axioms subst_jetAddData
#print axioms jet_add_body
#print axioms subst_jetAdd
#print axioms jet_add_at
#print axioms subst_jetScaleData
#print axioms jet_scale_body
#print axioms subst_jetScale
#print axioms jet_scale_at
#print axioms subst_jetActData
#print axioms jet_act_body
#print axioms subst_jetAct
#print axioms jet_act_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
