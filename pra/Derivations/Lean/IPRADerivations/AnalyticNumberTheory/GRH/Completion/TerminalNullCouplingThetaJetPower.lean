import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaJetConstant
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaJetAssoc

/-! Primitive recursion for powers of a finite series. -/

set_option autoImplicit false
set_option maxHeartbeats 1110000
set_option maxRecDepth 7100

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr sequence_congr_bounded)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def start : PTm 1 :=
  let a := fstT (fstT (var 0))
  let b := sndT (fstT (var 0))
  jetUnit (fstT a) (sndT a) (fstT b) (sndT b) (fstT (sndT (var 0)))

private def step : PTm 3 :=
  let a := fstT (fstT (var 2))
  let b := sndT (fstT (var 2))
  let c := sndT (var 2)
  jetMul (fstT a) (sndT a) (fstT b) (sndT b) (fstT c) (var 1) (sndT c)

/-- Compute every retained coefficient at once so each recursion
step reads a complete table for the previous exponent. -/
def jetPower (q F R S N A m : PTm n) :=
  ap2 (rec2 start step) m (productData q F R S N A)
ipra_subst jetPower [subst_ap2,subst_productData]

theorem jet_power_zero (q F R S N A : PTm n) :
    Γ ⊢[PRAAx] jetPower q F R S N A zero ≐ jetUnit q F R S N := by
  refine (rec2_zero start step _).eqTrans ?_
  change Γ ⊢[PRAAx] inst1 start (productData q F R S N A) ≐ _
  ipra_eval [inst1,start,productData,subst_jetUnit]

theorem jet_power_succ (q F R S N A m : PTm n) :
    Γ ⊢[PRAAx] jetPower q F R S N A (succ m) ≐ jetMul q F R S N (jetPower q F R S N A m) A := by
  refine (rec2_succ start step m _).eqTrans ?_
  change Γ ⊢[PRAAx] inst3 step m (jetPower q F R S N A m) (productData q F R S N A) ≐ _
  ipra_eval [step,productData,subst_jetMul]

theorem jet_power_succ_at (q F R S N A m i : PTm n) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] entry (jetPower q F R S N A (succ m)) i ≐
      cauchy jetEntry jetEntry q F R S (jetPower q F R S N A m) A i :=
  (entry_congr (jet_power_succ _ _ _ _ _ _ _) (.eqRefl _)).eqTrans
    (jet_mul_at _ _ _ _ _ _ _ _ hi)

#print axioms jet_power_zero
#print axioms jet_power_succ
#print axioms jet_power_succ_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
