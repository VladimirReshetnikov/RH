import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaJetMul
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaJetLinear
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaConstant
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaWeightedFold

/-! Constant tables act coefficientwise. The table with just the unit
in degree zero is idempotent and is fixed by scalar reduction. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 7300

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (sequence_congr_bounded)
open HeckeColengthResidueProductUnits (monic_residue_unit_square)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def jetConst (q F N X : PTm n) := sequence constantBody N (constantData q F X)
ipra_subst jetConst [subst_sequence,subst_constantData]

def jetUnit (q F R S N : PTm n) := jetConst q F N (unit (monicPacket q F R S))
ipra_subst jetUnit [subst_jetConst,subst_unit,subst_monicPacket]

theorem jet_const_mul (q F R S N X A : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] jetMul q F R S N (jetConst q F N X) A ≐ jetAct q F R S N X A := by
  refine sequence_congr_bounded _ _ _ _ _ ?_
  ipra_enter [hm] with [hq] using [subst_productData,subst_jetConst,subst_jetActData]
  ipra_scope m sh Δ shifting [q,F,R,S,X,A]
  refine (product_at _ _ _ _ _ _ _ _ _).eqTrans (Prf.eqTrans ?_ (jet_act_body _ _ _ _ _ _ _).eqSymm)
  have same : Δ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift (succ m)) ⟶
      inst2 jetEntry (var 0) (Syn.shift A') ≐ inst2 jetEntry (var 0) (Syn.shift A')) := by
    ipra_enter [_hi]
    exact .eqRefl _
  refine (cauchy_congr _ _ _ _ _ _ _ _ _ _ _ _ _ (jet_read constantBody _ _ _ hm) same).eqTrans ?_
  exact (cauchy_constant jetEntry q' F' R' S' X' A' m hq).eqTrans
    (mul_pair_congr _ _ _ _ (.eqRefl _) (jet_entry _ _))

private theorem unit_coefficient (q F R S i : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F)) :
    let U := unit (monicPacket q F R S)
    let v := inst2 constantBody i (constantData q F U)
    Γ ⊢[PRAAx] monicMul q F R S U v ≐ v := by
  intro U v
  unfold v
  ipra_cases (zero_or_succ i) as [z,s] with [hq,hF,hR]
  · ipra_rw [z,constant_zero] using [subst_monicMul,subst_inst2]
    exact monic_residue_unit_square q F R S hq hF hR
  · ipra_rw [s,constant_succ] using [subst_monicMul,subst_inst2]
    exact empty_product _ _ _ _ _

theorem jet_unit_square (q F R S N : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F)) :
    let u := jetUnit q F R S N
    Γ ⊢[PRAAx] jetMul q F R S N u u ≐ u := by
  refine (jet_const_mul _ _ _ _ _ _ _ (le_trans Common.one_le_two hq)).eqTrans ?_
  refine sequence_congr_bounded _ _ _ _ _ ?_
  ipra_enter [hi] with [hq,hF,hR] using [subst_jetActData,subst_jetUnit,subst_constantData,
    subst_unit,subst_monicPacket,pw]
  ipra_scope i sh Δ shifting [q,F,R,S]
  exact (jet_act_body _ _ _ _ _ _ _).eqTrans
    ((mul_pair_congr _ _ _ _ (.eqRefl _) (sequence_decode constantBody hi)).eqTrans
      (unit_coefficient q' F' R' S' i hq hF hR))

theorem jet_unit_one (q F R S N : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F)) :
    Γ ⊢[PRAAx] jetScale q F N one (jetUnit q F R S N) ≐ jetUnit q F R S N := by
  refine sequence_congr_bounded _ _ _ _ _ ?_
  ipra_enter [hi] with [hq,hF,hR] using [subst_jetScaleData,subst_jetUnit,subst_constantData,
    subst_unit,subst_monicPacket,pw]
  ipra_scope i sh Δ shifting [q,F,R,S]
  have h := unit_coefficient q' F' R' S' i hq hF hR
  refine (jet_scale_body _ _ _ _ _).eqTrans ?_
  refine (scalar_right_congr _ _ _ ((sequence_decode constantBody hi).eqTrans h.eqSymm)).eqTrans ?_
  exact (one_product _ _ _ _ _ _ (le_trans Common.one_le_two hq)).eqTrans h

#print axioms subst_jetConst
#print axioms subst_jetUnit
#print axioms jet_const_mul
#print axioms jet_unit_square
#print axioms jet_unit_one

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
